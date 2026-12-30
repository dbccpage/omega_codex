import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.TameSchwartz
noncomputable section
open Function Filter
namespace ArtinSoluble.L.Op.AcyclicCarriers
set_option linter.unusedSectionVars false
section
variable {V W : Type} [AddCommGroup V] [AddCommGroup W] {L L' : AddSubgroup V} {m n : ℕ} {x : V}

theorem le_away : L ≤ away m L := fun _ h => ⟨0, by simpa⟩
theorem away_div (r : ℕ) (h : m ^ r • x ∈ away m L) : x ∈ away m L := have ⟨n, h⟩ := h; ⟨n + r, by rwa [pow_add, mul_smul]⟩
theorem away_bind (f : V →+ W) {K} (h : x ∈ away m L) (k : ∀ y ∈ L, f y ∈ away m K) : f x ∈ away m K :=
  have ⟨n, h⟩ := h; away_div n (map_nsmul f _ x ▸ k _ h)
theorem away_mono (d : m ∣ n) (h : L ≤ L') : away m L ≤ away n L' := fun x ⟨r, k⟩ => by
  obtain ⟨a, rfl⟩ := d; exact ⟨r, by rw [mul_pow, mul_nsmul]; exact nsmul_mem (h k) _⟩

theorem small_lattice {ι : Type} [Finite ι] {P : ι → AddSubgroup V → Prop} (h0 : IsLattice L') (h : ∀ i, ∃ L, IsLattice L ∧ P i L) :
    ∃ L ≤ L', IsLattice L ∧ ∀ i, ∃ K, L ≤ K ∧ P i K := by
  have := Fintype.ofFinite ι
  choose K hK k using h
  refine ⟨L' ⊓ ⨅ i, K i, inf_le_left, ⟨?_, fun x => ?_⟩, fun i => ⟨_, inf_le_right.trans (iInf_le _ i), k i⟩⟩
  · exact (Submodule.fg_iff_addSubgroup_fg (L' ⊓ ⨅ i, K i).toIntSubmodule).1 (((Submodule.fg_iff_addSubgroup_fg L'.toIntSubmodule).2 h0.fg).of_le fun _ h => h.1)
  choose n n0 hn using fun i => (hK i).full x
  obtain ⟨a, a0, ha⟩ := h0.full x
  refine ⟨a * ∏ i, n i, by simp [a0, Finset.prod_eq_zero_iff, n0], by rw [mul_nsmul]; exact nsmul_mem ha _, AddSubgroup.mem_iInf.2 fun i => ?_⟩
  obtain ⟨b, e⟩ := (Finset.dvd_prod_of_mem n (Finset.mem_univ i)).mul_left a
  rw [e, mul_nsmul]; exact nsmul_mem (hn i) _

theorem exists_coprime (h : IsLattice L) (m) (x : V) : ∃ n : ℕ, n.Coprime m ∧ n • x ∈ away m L := by
  obtain ⟨n, n0, k⟩ := h.full x
  induction n using induction_on_primes generalizing x with
  | zero => exact (n0 rfl).elim
  | one => exact ⟨1, by simp, le_away k⟩
  | prime_mul q a hq ih =>
    obtain ⟨n, co, k⟩ := ih (q • x) (right_ne_zero_of_mul n0) (by rwa [← mul_nsmul])
    rcases Nat.coprime_or_dvd_of_prime hq m with c | ⟨b, rfl⟩
    · exact ⟨n * q, co.mul_left c, by rwa [mul_smul]⟩
    · exact ⟨n, co, away_div 1 (by convert nsmul_mem k b using 1; module)⟩

theorem finite_cosets (h : IsLattice L) (h' : IsLattice L') (d : m ∣ n) : (QuotientAddGroup.mk' (away n L) '' away m L').Finite := by
  let q := QuotientAddGroup.mk' (away n L)
  have := (AddGroup.fg_iff_addSubgroup_fg _).2 h'.fg
  let F := (q.comp L'.subtype).range
  have : Finite F := AddCommGroup.finite_of_fg_torsion _ (by
    rintro ⟨_, x, rfl⟩
    obtain ⟨a, a0, k⟩ := h.full x
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨a, by omega, Subtype.ext ((QuotientAddGroup.eq_zero_iff _).2 (le_away k))⟩)
  refine (Set.finite_coe_iff.1 this).subset ?_
  rintro _ ⟨x, ⟨r, k⟩, rfl⟩
  have inj : Injective (nsmulAddMonoidHom (α := V ⧸ away n L) (m ^ r)) := (injective_iff_map_eq_zero _).2 (by
    rintro ⟨y⟩ e
    obtain ⟨s, z⟩ := away_mono d le_rfl ⟨r, (QuotientAddGroup.eq_zero_iff (N := away n L) (m ^ r • y)).1 e⟩
    exact (QuotientAddGroup.eq_zero_iff y).2 (away_div s z))
  obtain ⟨y, e⟩ := Finite.surjective_of_injective (f := fun y : F => m ^ r • y) (fun a b e => Subtype.ext (inj (congrArg Subtype.val e))) ⟨_, ⟨_, k⟩, rfl⟩
  have : y.1 = q x := inj (congrArg Subtype.val e)
  exact (congrArg (· ∈ F) this).mp y.2
end

variable {p m c : ℕ} [Fact p.Prime] {k V : Type} [Field k] [NumberField k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Module ℚ V]
  {𝔠 : Cut p} {𝒰 : Set (Submodule k V)} {U W : Submodule k V} {φ : V → ℤ} {L : AddSubgroup V} {x : V}

theorem exists_form (l : V →ₗ[ℚ] ℚ) : ∃ χ : V →ₗ[k] k, ∀ v, Algebra.trace ℚ k (χ v) = l v := by
  let e := (Algebra.traceForm ℚ k).toDual (traceForm_nondegenerate ℚ k)
  have ext : ∀ {x y : k}, (∀ a, Algebra.trace ℚ k (x * a) = Algebra.trace ℚ k (y * a)) → x = y := fun h => e.injective (LinearMap.ext h)
  have : ∀ v, ∃ b, ∀ a, Algebra.trace ℚ k (b * a) = l (a • v) := fun v =>
    (e.surjective (l ∘ₗ (LinearMap.toSpanSingleton k V v).restrictScalars ℚ)).imp fun _ h => DFunLike.congr_fun h
  choose χ h using this
  exact ⟨⟨⟨χ, fun _ _ => ext (by simp [add_mul, h])⟩, fun b v => ext fun a => by
    dsimp; rw [h, mul_rotate, mul_assoc, h, mul_smul]⟩, fun v => by simpa using h v 1⟩

theorem hyper₀ (h : IsLattice L) (hx : x ∉ away m L) {ι : Type} [Finite ι] (y : ι → V) (hy : ∀ i, y i ≠ 0) :
    ∃ χ : V →ₗ[k] k, (∀ a ∈ away m L, χ x ≠ χ a) ∧ ∀ i, χ (y i) ≠ 0 := by
  have := IsAddTorsionFree.of_module_rat V
  have : L.toIntSubmodule.IsLattice ℚ := ⟨(Submodule.fg_iff_addSubgroup_fg _).2 h.fg, Submodule.eq_top_iff'.2 fun v => by
    obtain ⟨n, n0, k⟩ := h.full v
    rw [← Submodule.smul_mem_iff _ ((Nat.cast_ne_zero (R := ℚ)).2 n0), Nat.cast_smul_eq_nsmul]; exact Submodule.subset_span k⟩
  let Z := (Int.castAddHom ℚ).range
  obtain ⟨n, b, sp⟩ : ∃ (n : ℕ) (b : Module.Basis (Fin n) ℚ V), Submodule.span ℤ (.range b) = L.toIntSubmodule := by
    let b := Module.finBasis ℤ L.toIntSubmodule
    refine ⟨_, b.extendOfIsLattice ℚ, ?_⟩
    rw [show ⇑(b.extendOfIsLattice ℚ) = L.toIntSubmodule.subtype ∘ b by ext; simp, Set.range_comp, ← Submodule.map_span, b.span_eq]; simp
  have mem : ∀ v, v ∈ L ↔ ∀ i, b.coord i v ∈ Z := fun v => (SetLike.ext_iff.1 sp v).symm.trans (b.mem_span_iff_repr_mem ℤ v)
  obtain ⟨i, hi⟩ : ∃ i, b.coord i x ∉ away m Z := by
    by_contra! a
    choose r hr using a
    obtain ⟨R, le⟩ := Finite.exists_le r
    exact hx ⟨R, (mem _).2 fun i => by rw [map_nsmul, ← pow_sub_mul_pow m (le i), mul_smul]; exact nsmul_mem (hr i) _⟩
  obtain ⟨μ, μ0, μZ⟩ : ∃ μ : V →ₗ[ℚ] ℚ, (∀ i, μ (y i) ≠ 0) ∧ ∀ o : Option (Fin n), μ (o.elim x b) ∈ Z := by
    obtain ⟨μ, h⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) y hy
    obtain ⟨d, k⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun o : Option (Fin n) => μ (o.elim x b)
    exact ⟨d.1 • μ, by simpa using h, k⟩
  have μL : L.toIntSubmodule ≤ (Z.comap μ.toAddMonoidHom).toIntSubmodule := sp ▸ Submodule.span_le.2 (Set.range_subset_iff.2 fun i => μZ (some i))
  obtain ⟨r, hr⟩ := ((eventually_all (l := cofinite) (p := fun j (r : ℕ) => (b.coord i + r • μ) (y j) ≠ 0)).2 fun j =>
    (Injective.tendsto_cofinite (f := fun r : ℕ => (b.coord i + r • μ) (y j)) fun _ _ => by simp [μ0]).eventually (eventually_cofinite_ne 0)).exists
  obtain ⟨χ, e⟩ := exists_form (k := k) (b.coord i + r • μ)
  refine ⟨χ, fun a ha eq => hi ?_, fun j z => hr j (by rw [← e, z, map_zero])⟩
  have : (b.coord i + r • μ) a ∈ away m Z := away_bind (b.coord i + r • μ).toAddMonoidHom ha fun v k => le_away (Z.add_mem ((mem v).1 k i) (Z.nsmul_mem (μL k) r))
  rw [← e, ← eq, e] at this
  exact (add_mem_cancel_right (le_away (Z.nsmul_mem (μZ none) r))).1 this

theorem hyper (h : IsLattice L) (hx : ∀ u ∈ W, x - u ∉ away m L) {ι : Type} [Finite ι] (Y : ι → Submodule k V) (S : Submodule k V) :
    ∃ χ : V →ₗ[k] k, W ≤ χ.ker ∧ (∀ u ∈ χ.ker, x - u ∉ away m L) ∧ ∀ i, χ.ker ⊓ Y i ≤ S → Y i ≤ S ∨ χ.ker ⊓ Y i ≤ W := by
  choose y hy n using fun i : {i // ¬ Y i ⊓ S ≤ W} => SetLike.not_le_iff_exists.1 i.2
  obtain ⟨χ, a, b⟩ := hyper₀ (k := k) (m := m) (L := L.map W.mkQ.toAddMonoidHom) (x := W.mkQ x)
    ⟨(Submodule.fg_iff_addSubgroup_fg _).1 (((Submodule.fg_iff_addSubgroup_fg L.toIntSubmodule).2 h.fg).map W.mkQ.toAddMonoidHom.toIntLinearMap),
      W.mkQ_surjective.forall.2 fun v => (h.full v).imp fun n k => ⟨k.1, _, k.2, rfl⟩⟩ (by
      rintro ⟨r, l, hl, e⟩
      have m0 : (m ^ r : ℕ) ≠ (0 : k) := Nat.cast_ne_zero.2 (pow_ne_zero _ fun z => hx 0 (zero_mem _) ⟨1, by simp [z]⟩)
      refine hx _ (W.smul_mem ((m ^ r : ℕ) : k)⁻¹ ((Submodule.Quotient.eq W (x := m ^ r • x) (y := l)).1 e.symm)) ⟨r, ?_⟩
      rwa [← Nat.cast_smul_eq_nsmul k, smul_sub, smul_inv_smul₀ m0, Nat.cast_smul_eq_nsmul, sub_sub_cancel]) (fun i => W.mkQ (y i)) fun i => by simpa using n i
  refine ⟨χ ∘ₗ W.mkQ, W.ker_mkQ.ge.trans (LinearMap.ker_le_ker_comp _ _), fun u (z : χ (W.mkQ u) = 0) ⟨r, k⟩ =>
    a (W.mkQ (x - u)) ⟨r, _, k, rfl⟩ (by rw [map_sub, map_sub, z, sub_zero]), fun i le => ?_⟩
  refine (em' (Y i ⊓ S ≤ W)).imp (fun n v hv => ?_) fun k v h => k ⟨h.2, le h⟩
  refine (S.sub_mem_iff_left (S.smul_mem (χ (W.mkQ v) / χ (W.mkQ (y ⟨i, n⟩))) (hy ⟨i, n⟩).2)).1 (le ⟨?_, sub_mem hv ((Y i).smul_mem _ (hy ⟨i, n⟩).1)⟩)
  simp [-Submodule.mkQ_apply, b ⟨i, n⟩]

theorem kill_move (h : Kill c U φ) (Q : AddSubgroup V) (hQ : ∀ u ∈ U, ∃ n : ℕ, n.Coprime c ∧ n • u ∈ Q) : ∃ (r n : ℕ) (u : Fin n → V), (∀ i, u i ∈ Q) ∧
    (∀ i, u i ∈ U ∧ Periodic φ (c ^ r • u i)) ∧ ∀ x, ∑ a : Fin n → Fin (c ^ r), φ (x + ∑ i, (a i : ℕ) • u i) = 0 := by
  obtain ⟨r, n, u, hu, z⟩ := h
  have : ∀ i, ∃ b : ℤ, u i + b • c ^ r • u i ∈ Q := fun i => by
    obtain ⟨n, co, k⟩ := hQ _ (hu i).1
    obtain ⟨a, b, e⟩ := (co.pow_right r).isCoprime
    exact ⟨-b, by convert zsmul_mem k a using 1; push_cast at e; match_scalars; linear_combination -e⟩
  choose b hb using this
  refine ⟨r, n, _, hb, fun i => ⟨add_mem (hu i).1 (zsmul_mem (nsmul_mem (hu i).1 _) _), by rw [smul_add]; exact (hu i).2.add_period (((hu i).2.zsmul _).nsmul _)⟩,
    fun x => (Fintype.sum_congr _ _ fun a => ?_).trans (z x)⟩
  simp only [smul_add, Finset.sum_add_distrib, ← add_assoc]
  exact Finset.sum_induction _ (Periodic φ) (fun _ _ => .add_period) (by simp) (fun i _ => ((hu i).2.zsmul _).nsmul _) _

def good (𝔠 : Cut p) (𝒰 : Set (Submodule k V)) : AddSubgroup (V → ℤ) := ⟨⟨⟨{φ | Good 𝔠 𝒰 φ}, Good.add⟩, Good.zero⟩, fun h => Good.map h (-AddMonoidHom.id ℤ)⟩

variable (𝔠 𝒰 φ L) in
structure Fine : Prop where
  good : Good 𝔠 𝒰 φ
  per : ∀ a ∈ away p L, Periodic φ a
  miss : ∀ U ∈ insert ⊥ 𝒰, ∀ u ∈ U, ∀ a ∈ away 𝔠.d L, φ (u + a) = 0

def res (Λ : AddSubgroup V) (q : V ⧸ Λ) : Module.End ℤ (V → ℤ) := (Set.indicatorHom ℤ {v : V | ↑v = q}).toIntLinearMap
open Classical in
theorem res_apply (Λ : AddSubgroup V) (q v) : res Λ q φ v = if (v : V ⧸ Λ) = q then φ v else 0 := Set.indicator_apply _ _ _

theorem Fine.res (h : Fine 𝔠 𝒰 φ L) (hL : IsLattice L) (q) : Fine 𝔠 𝒰 (res (away (p * 𝔠.d) L) q φ) L := by
  have per : ∀ a ∈ away (p * 𝔠.d) L, Periodic φ a → Periodic (AcyclicCarriers.res _ q φ) a := fun a m k v => by rw [res_apply, res_apply, k, QuotientAddGroup.mk_add_of_mem _ m]
  have z : ∀ v, φ v = 0 → AcyclicCarriers.res _ q φ v = 0 := fun v e => by simp [res_apply, e]
  have a := fun a m => per a (away_mono (dvd_mul_right _ _) le_rfl m) (h.per a m)
  have b := fun U m u k a l => z _ (h.miss U m u k a l)
  refine ⟨⟨⟨h.1.tame.supp.imp fun _ k => ⟨k.1, fun v n => k.2 v (mt (z v) n)⟩, L, hL, a⟩, ⟨L, hL, b _ (.inl rfl)⟩, fun U m => ⟨L, hL, b U (.inr m)⟩, fun 𝒯 s n => ?_⟩, a, b⟩
  obtain ⟨r, n, u, m, hu, e⟩ := kill_move (h.1.kill 𝒯 s n) _ fun u _ => exists_coprime hL _ u
  replace m := fun i => away_mono (𝔠.dvd.mul_left p) le_rfl (m i)
  refine ⟨r, n, u, fun i => (hu i).imp id (per _ (nsmul_mem (m i) _)), fun v => ?_⟩
  have := fun a : Fin n → Fin (𝔠.c ^ r) => QuotientAddGroup.mk_add_of_mem v (sum_mem (t := .univ) fun i _ => nsmul_mem (m i) (a i))
  rw [Fintype.sum_congr _ _ fun a => by rw [res_apply, this a]]; simp [e]

def θ (T : AddSubgroup V) : AddMonoidAlgebra ℤ T →ₐ[ℤ] Module.End ℤ (V → ℤ) :=
  AddMonoidAlgebra.lift ℤ _ _ ⟨⟨fun u : Multiplicative T => LinearMap.funLeft ℤ ℤ (· + u.toAdd.1), by ext; simp⟩, fun _ _ => by ext; simp [add_assoc]⟩
theorem θ_single {T : AddSubgroup V} (u : T) : θ T (.single u 1) φ = fun v => φ (v + u) := by ext; simp [θ]

theorem Fine.θ (h : Fine 𝔠 𝒰 φ L) (hL : IsLattice L) (e) : θ (away 𝔠.c L) e φ ∈ AcyclicCarriers.good 𝔠 𝒰 ∧ (∀ a ∈ L, Periodic (θ _ e φ) a) ∧
    ∀ v, (∀ u ∈ away 𝔠.c L, φ (v + u) = 0) → θ _ e φ v = 0 := by
  induction' e using AddMonoidAlgebra.induction_on with u a b h k r a h
  · rw [AddMonoidAlgebra.of_apply, θ_single, toAdd_ofAdd]
    have b : ∀ U ∈ insert ⊥ 𝒰, Miss 𝔠.d U fun v => φ (v + u) := fun U m => ⟨L, hL, fun w k a l => by
      simpa only [add_assoc] using h.miss U m w k _ (add_mem l (away_mono 𝔠.dvd le_rfl u.2))⟩
    obtain ⟨K, hK, s⟩ := h.1.tame.supp
    refine ⟨⟨⟨⟨K ⊔ .closure {u.1}, ⟨hK.fg.sup ⟨{u.1}, by simp⟩, fun v => (hK.full v).imp fun _ => And.imp id AddSubgroup.mem_sup_left⟩, fun v n =>
      (add_mem_cancel_right (le_away (AddSubgroup.mem_sup_right (AddSubgroup.mem_closure_singleton_self u.1)))).1 (away_mono dvd_rfl le_sup_left (s _ n))⟩,
      L, hL, fun a m => (h.per a m).add_const _⟩, b _ (.inl rfl), fun U m => b U (.inr m), fun 𝒯 s n => ?_⟩, fun a m => (h.per a (le_away m)).add_const _, fun v k => k u u.2⟩
    obtain ⟨r, n, w, a, z⟩ := h.1.kill 𝒯 s n
    exact ⟨r, n, w, fun i => ⟨(a i).1, (a i).2.add_const _⟩, fun v => by simpa only [add_right_comm] using z (v + u)⟩
  · rw [map_add]; exact ⟨add_mem h.1 k.1, fun a m => (h.2.1 a m).add (k.2.1 a m), fun v z => by simp [h.2.2 v z, k.2.2 v z]⟩
  · rw [map_smul]; exact ⟨zsmul_mem h.1 r, fun a m => (h.2.1 a m).smul r, fun v z => (congrArg (r • ·) (h.2.2 v z)).trans (smul_zero r)⟩

def Adds {ι : Type} (𝔠 : Cut p) (W : Submodule k V) (𝒰 : ι → Set (Submodule k V)) (φ : ι → V → ℤ) : Set (Module.End ℤ (V → ℤ)) :=
  {e | ∃ χ : V →ₗ[k] k, χ ≠ 0 ∧ W ≤ χ.ker ∧ ∀ i, Good 𝔠 (𝒰 i) (e (φ i)) ∧ (W ≤ sInf (𝒰 i) → Good 𝔠 (insert χ.ker (𝒰 i)) (e (φ i)))}

theorem frequency (hL : IsLattice L) (P : Ideal (AddMonoidAlgebra ℤ (away c L))) [P.IsPrime] (hc : (c : AddMonoidAlgebra ℤ (away c L)) ∉ P) : ∃ S : Submodule k V,
    (∀ U ≤ S, ∀ φ, Kill c U φ → ∃ e ∉ P, θ _ e φ = 0) ∧ ∀ U, ¬ U ≤ S → ∃ e ∉ P, ∀ φ, (∀ a ∈ L, Periodic φ a) → Kill c U (θ _ e φ) := by
  let Q : AddSubgroup V := ((Ideal.Quotient.mk P).toMonoidHom.comp (AddMonoidAlgebra.of ℤ _)).ker.toAddSubgroup'.map (away c L).subtype
  refine ⟨{
    carrier := {y | ∀ a : k, ∃ n : ℕ, n.Coprime c ∧ n • a • y ∈ Q}
    zero_mem' := fun _ => ⟨1, by simp⟩
    add_mem' := fun h k a => have ⟨n, a1, a2⟩ := h a; have ⟨m, b1, b2⟩ := k a
      ⟨n * m, a1.mul_left b1, by convert add_mem (nsmul_mem a2 m) (nsmul_mem b2 n) using 1; module⟩
    smul_mem' := fun b y h a => by simpa only [mul_smul] using h (a * b) }, fun U le φ h => ?_, fun U n => ?_⟩
  · obtain ⟨r, n, u, m, -, z⟩ := kill_move h Q fun u m => by simpa using le m 1
    have : ∀ a : Fin n → Fin (c ^ r), ∃ t, Ideal.Quotient.mk P (.single t 1) = 1 ∧ t.1 = ∑ i, (a i : ℕ) • u i := fun a => Q.sum_mem fun i _ => nsmul_mem (m i) _
    choose t t1 te using this
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast] at hc
    exact ⟨∑ a, .single (t a) 1, by rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]; simp [t1, hc], by ext v; simp [θ_single, te, z]⟩
  obtain ⟨y, hy, n⟩ := SetLike.not_le_iff_exists.1 n
  obtain ⟨a, ha⟩ := not_forall.1 n
  obtain ⟨n, co, m⟩ := exists_coprime hL c (a • y)
  refine ⟨.single ⟨_, m⟩ 1 - 1, fun h => ha ⟨n, co, ⟨_, m⟩, Ideal.Quotient.eq.2 h, rfl⟩, fun φ per => ?_⟩
  have hu := nsmul_mem (U.smul_mem a hy) n
  generalize n • a • y = u at m hu
  rw [map_sub, map_one, LinearMap.sub_apply, θ_single]
  obtain ⟨r, m⟩ := m
  refine ⟨r, 1, fun _ => u, fun _ => ⟨hu, ((per _ m).add_const u).sub (per _ m)⟩, fun v => ?_⟩
  have := Finset.sum_range_sub (fun i => φ (v + i • u)) (c ^ r)
  rw [per _ m, zero_nsmul, add_zero, sub_self, Finset.sum_range] at this
  exact (Fintype.sum_equiv (.funUnique _ _) _ _ fun a => by simp [succ_nsmul, add_assoc]).trans this

variable {ι : Type} [Finite ι] {𝒰 : ι → Set (Submodule k V)} {φ : ι → V → ℤ}

theorem on_coset (fin : ∀ i, (𝒰 i).Finite) (hL : IsLattice L) (h : ∀ i, Fine 𝔠 (𝒰 i) (φ i) L) (hW : ∀ i, Fine 𝔠 {W} (φ i) L) (hx : ∀ u ∈ W, x - u ∉ away (p * 𝔠.d) L) :
    res (away (p * 𝔠.d) L) x ∈ away 𝔠.c (.closure (Adds 𝔠 W 𝒰 φ)) := by
  let R := AddMonoidAlgebra ℤ (away 𝔠.c L)
  let π := res (away (p * 𝔠.d) L) x
  let J : Ideal R := {
    carrier := {e | ∀ r, θ _ (r * e) * π ∈ AddSubgroup.closure (Adds 𝔠 W 𝒰 φ)}
    zero_mem' := by simp
    add_mem' := fun a b r => by rw [mul_add, map_add, add_mul]; exact add_mem (a r) (b r)
    smul_mem' := fun s e h r => by rw [smul_eq_mul, ← mul_assoc]; exact h _ }
  suffices (𝔠.c : R) ∈ J.radical from this.imp fun n h => by simpa using h 1
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro P ⟨le, _⟩
  by_contra hc
  obtain ⟨S, dead, live⟩ := frequency (k := k) hL P hc
  have := fun i => (fin i).powerset.to_subtype
  have := Fintype.ofFinite (Σ i, 𝒫 𝒰 i)
  obtain ⟨χ, wχ, ms, gen⟩ := hyper hL hx (fun j : Σ i, 𝒫 𝒰 i => sInf j.2.1) S
  have g := fun i => ((h i).res hL x).θ hL
  have key : ∀ j : Σ i, 𝒫 𝒰 i, ∃ e ∉ P, W ≤ sInf j.2.1 ∧ χ.ker ⊓ sInf j.2.1 ≠ ⊥ → ∀ r, Kill 𝔠.c (χ.ker ⊓ sInf j.2.1) (θ _ (e * r) (π (φ j.1))) := fun j => by
    rcases em' (W ≤ sInf j.2.1 ∧ χ.ker ⊓ sInf j.2.1 ≠ ⊥) with n | ⟨a, b⟩
    · exact ⟨1, P.primeCompl.one_mem, fun h => (n h).elim⟩
    rcases em' (χ.ker ⊓ sInf j.2.1 ≤ S) with n | s
    · exact (live _ n).imp fun e k => ⟨k.1, fun _ r => by rw [map_mul]; exact k.2 _ (g _ r).2.1⟩
    obtain ⟨e, n, z⟩ : ∃ e ∉ P, θ _ e (π (φ j.1)) = 0 := (gen j s).elim (fun l => dead _ l _ (((h _).res hL x).1.kill _ j.2.2 (ne_bot_of_le_ne_bot b inf_le_right)))
      fun l => dead W ((le_inf wχ a).trans s) _ (by simpa using ((hW j.1).res hL x).1.kill _ subset_rfl (by simpa using ne_bot_of_le_ne_bot b l))
    exact ⟨e, n, fun _ r => by rw [mul_comm e, map_mul, Module.End.mul_apply, z, map_zero]; exact ⟨0, 0, 0, by simp⟩⟩
  choose e n kl using key
  refine P.primeCompl.prod_mem (t := .univ) (fun j _ => n j) (le fun r => AddSubgroup.subset_closure ⟨χ, fun z => ms x (by simp [z]) (by simp), wχ, fun i => ?_⟩)
  obtain ⟨a : Good _ _ _, -, z⟩ := g i (r * ∏ j, e j)
  refine ⟨a, fun w => ⟨a.1, a.2, Set.forall_mem_insert.2 ⟨⟨L, hL, fun u hu b hb => z _ fun t ht => ?_⟩, a.3⟩, fun 𝒯 s => ?_⟩⟩
  · rw [res_apply, if_neg]
    rw [QuotientAddGroup.mk_add_of_mem _ (away_mono (𝔠.dvd.mul_left p) le_rfl ht), QuotientAddGroup.mk_add_of_mem _ (away_mono (dvd_mul_left _ p) le_rfl hb)]
    exact fun e => ms u hu (QuotientAddGroup.eq_iff_sub_mem.1 e.symm)
  rw [← Set.mem_powerset_iff, Set.powerset_insert] at s
  rcases s with s | ⟨𝒯, s, rfl⟩
  · exact a.kill 𝒯 s
  obtain ⟨r', eq⟩ := (Finset.dvd_prod_of_mem e (Finset.mem_univ ⟨i, 𝒯, s⟩)).mul_left r
  rw [sInf_insert, eq]
  exact fun ne => kl ⟨i, 𝒯, s⟩ ⟨w.trans (sInf_le_sInf s), ne⟩ r'

theorem exists_fine [Nonempty ι] (fin : ∀ i, (𝒰 i).Finite) (h : ∀ i, Good 𝔠 (𝒰 i) (φ i)) : ∃ L, IsLattice L ∧ ∀ i, Fine 𝔠 (𝒰 i) (φ i) L := by
  have := fun i => ((fin i).insert ⊥).to_subtype
  obtain ⟨_, h0, -⟩ := (h (Classical.arbitrary ι)).origin
  obtain ⟨K, -, hK, a⟩ := small_lattice h0 fun i => (h i).tame.per
  have ms : ∀ j : Σ i, ↥(insert ⊥ (𝒰 i)), Miss 𝔠.d j.2.1 (φ j.1) := fun j => j.2.2.elim (fun e => by rw [e]; exact (h _).origin) ((h _).miss _)
  obtain ⟨L, le, hL, b⟩ := small_lattice hK ms
  exact ⟨L, hL, fun i => ⟨h i, fun x m => (a i).elim fun _ k => k.2 x (away_mono dvd_rfl (le.trans k.1) m),
    fun U m u hu x hx => (b ⟨i, U, m⟩).elim fun _ k => k.2 u hu x (away_mono dvd_rfl k.1 hx)⟩⟩

theorem partition (fin : ∀ i, (𝒰 i).Finite) (h : ∀ i, Good 𝔠 (𝒰 i) (φ i)) (hW : ∀ i, Good 𝔠 {W} (φ i)) :
    ∃ n, ∃ e ∈ AddSubgroup.closure (Adds 𝔠 W 𝒰 φ), ∀ i, e (φ i) = 𝔠.c ^ (n : ℕ) • φ i := by
  classical
  cases isEmpty_or_nonempty ι
  · exact ⟨0, 0, zero_mem _, isEmptyElim⟩
  obtain ⟨L, hL, f⟩ := exists_fine (𝔠 := 𝔠) (𝒰 := Sum.elim 𝒰 fun _ => {W}) (φ := Sum.elim φ φ) (by simpa) (Sum.forall.2 ⟨h, hW⟩)
  have F : (⋃ i, QuotientAddGroup.mk' (away (p * 𝔠.d) L) '' support (φ i)).Finite := Set.finite_iUnion fun i =>
    (h i).tame.supp.elim fun K k => (finite_cosets hL k.1 (dvd_mul_right _ _)).subset (Set.image_mono k.2)
  obtain ⟨n, m⟩ : ∑ q ∈ F.toFinset, res _ q ∈ away 𝔠.c (.closure (Adds 𝔠 W 𝒰 φ)) := sum_mem fun q m => by
    obtain ⟨i, x, n, rfl⟩ := Set.mem_iUnion.1 (F.mem_toFinset.1 m)
    refine on_coset fin hL (fun i => f (.inl i)) (fun i => f (.inr i)) fun u hu ⟨r, m⟩ => n ?_
    obtain ⟨a, b, e⟩ := (Nat.Coprime.pow r r ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 𝔠.coprime)).isCoprime
    refine (congrArg (φ i) ?_).trans (((f (.inr i)).per (b • 𝔠.d ^ r • (x - u)) (AddSubgroup.zsmul_mem (away _ L) ⟨r, by rwa [smul_smul, ← mul_pow]⟩ b) _).trans
      ((f (.inr i)).miss W (.inr rfl) u hu (a • p ^ r • (x - u)) (AddSubgroup.zsmul_mem (away _ L) ⟨r, by rwa [← mul_nsmul, ← mul_pow]⟩ a)))
    push_cast at e
    linear_combination (norm := module) -(e • (x - u))
  refine ⟨n, _, m, fun i => ?_⟩
  rw [LinearMap.smul_apply]; congr 1; ext v
  simp only [LinearMap.sum_apply, Finset.sum_apply, res_apply, Finset.sum_ite_eq]
  exact ite_eq_left_iff.2 fun k => (by_contra fun z => k (F.mem_toFinset.2 (Set.mem_iUnion.2 ⟨i, v, z, rfl⟩)) : φ i v = 0).symm

end ArtinSoluble.L.Op.AcyclicCarriers
