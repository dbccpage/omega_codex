import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation.Twist
noncomputable section
namespace ArtinAllFields.EF.MC.Annihilation
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Matrix Lines
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} {ι A O L κ : Type} [Fintype ι] [DecidableEq ι]
  [CommRing A] [CommRing O] [IsDomain O] [ValuationRing O] [Field κ] [Field L] [Algebra A O] [Algebra A κ] [Algebra O κ] [IsScalarTower A O κ]
  {X Q S T : F.Lev} {ρ : MatRep F.G ι A} {c : Conds B F ι O}

theorem exists_prim [Algebra O L] [IsFractionRing O L] [Algebra A L] [IsScalarTower A O L] {I m n : Type} [Fintype n] {H : Families A A I ι}
    {D : Matrix m n A} {u} (P : Presents H D u) {b} (hb : b ∈ H L) (ne : b ≠ 0) : ∃ (s : L) (y : I → ι → O),
      (∀ t i, algebraMap O L (y t i) = s * b t i) ∧ (fun t i => algebraMap O κ (y t i)) ∈ H κ ∧ (fun t i => algebraMap O κ (y t i)) ≠ 0 := by
  obtain ⟨x, hx : mvec D x = 0, rfl⟩ := (P L).surjOn hb
  obtain ⟨j₀, h₀⟩ : ∃ j, x j ≠ 0 := by contrapose! ne; ext; simp [mvec, ne]
  have : Nonempty n := ⟨j₀⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => ValuationRing.valuation O L (x j)
  have x0 : x j ≠ 0 := fun e => h₀ (by simpa [e] using hj j₀)
  have : ∀ i, ∃ y : O, algebraMap O L y = (x j)⁻¹ * x i := fun i => (ValuationRing.mem_integer_iff O L _).1 (by
    rw [Valuation.mem_integer_iff, map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (hj i) zero_le)
  choose y hy using this
  have up : ∀ {m : Type} (M : Matrix m n A) i, algebraMap O L (mvec M y i) = (x j)⁻¹ * mvec M x i := fun M i =>
    (map_matVec (IsScalarTower.toAlgHom A O L).toLinearMap M y i).trans (by simp [mvec, hy, Finset.mul_sum])
  have dn : ∀ {m : Type} (M : Matrix m n A) i, algebraMap O κ (mvec M y i) = mvec M (fun j => algebraMap O κ (y j)) i := fun M =>
    map_matVec (IsScalarTower.toAlgHom A O κ).toLinearMap M y
  have null : mvec D (fun j => algebraMap O κ (y j)) = 0 := funext fun i => by
    rw [← dn, show mvec D y i = 0 by simpa [hx] using up D i]; exact map_zero _
  refine ⟨_, fun t => mvec (u t) y, fun t => up _, ?_⟩
  simp only [dn]
  refine ⟨(P κ).mapsTo null, fun e => ?_⟩
  have := congrFun ((P κ).injOn null (x₂ := 0) (by ext; simp [mvec]) (e.trans (by ext; simp [mvec]))) j
  simp [show y j = 1 by simpa [x0] using hy j] at this

theorem tames_stable (S : F.Lev) (g : F.G) (z) (h : z ∈ tames S) : g • z ∈ tames S :=
  ⟨S.isLevel.stable g g.2 z h.1, mt Place.smul_mem_pPlaces.1 h.2⟩

theorem exists_restrict {G Ω V : Type} [Group G] [TopologicalSpace G] [MulAction G Ω] [AddCommGroup V] [Module A V] {π : Representation A G V}
    {J} {Z Z' : Set Ω} {b} (h : IsSymbol A π J Z b) (l : Z' ⊆ Z) (st : ∀ g : G, ∀ z ∈ Z', g • z ∈ Z') :
    ∃ b', IsSymbol A π J Z' b' ∧ ∀ z ∈ Z', ∀ z' ∈ Z', b' (z, z') = b (z, z') := by
  classical
  have st : ∀ (g : G) z, g • z ∈ Z' ↔ z ∈ Z' := fun g z => ⟨fun h => inv_smul_smul g z ▸ st g⁻¹ _ h, st g z⟩
  refine ⟨fun t => if t.1 ∈ Z' ∧ t.2 ∈ Z' then b t else 0, ⟨fun _ _ h => if_neg h, fun x a y b z c => ?_, fun g x y => ?_, fun z a g hg => ?_,
    fun z a => ?_⟩, fun _ a _ b => if_pos ⟨a, b⟩⟩
  · simpa [a, b, c] using h.add x (l a) y (l b) z (l c)
  · simp only [st, h.equiv, apply_ite (π g), map_zero]
  · simp [h.unr z (l a) g hg]
  · simpa [st, a] using h.cont z (l a)

theorem fixed_eq_zero [Algebra A L] {g} (h : algebraMap A L (1 - ρ g).det ≠ 0) {x : ι → L} (e : ρ.tensor L g x = x) : x = 0 := by
  rw [RingHom.map_det, map_sub, map_one] at h
  exact eq_zero_of_mulVec_eq_zero h (by rw [sub_mulVec, one_mulVec, sub_eq_zero]; exact ((matVec_map_algebraMap (R' := L) _ x).trans e).symm)

variable [B.Over F.G] [IsCNL A] [PComplete p A]

theorem Ok.ne_of_slopes {σ : Type} {q : σ → Marked p} (ok : Ok (algebraMap A O) ρ T c) (d : S.DeepLE T) (ne : (tames S).Nonempty)
    (rep : (ρ.base κ).IsRep A S.set) (deep : ∀ i, (q i).IsDeep F.G) {u : O} {t : σ → O} (u0 : u ≠ 0)
    (hτ : ∀ i, ρ.base O (inK F.G (q i).τ) = (1 + u * t i) • 1) (hφ : ∀ i, ρ.base O (inK F.G (q i).φ) = (1 + u) • 1)
    (reg : ∀ w ∈ tames S, localInv (ρ.base κ).lin w = ⊥)
    (rest : ∀ w ∈ T, w ∉ S.set ∪ primes F.G q → ∃ g : F.G, ↑g ∈ w.D ∧ (1 - ρ.base κ g).det ≠ 0)
    (kill : (ρ.base κ).cocycles A (S.set ∪ primes F.G q) ⊓ (sat (c.map (algebraMap O κ)) ⊓ trivialOn (ρ.base κ).lin (tames S) ⊓
      ⨅ i, slope ι F.G (q i) (algebraMap O κ (t i))) ≤ LinearMap.range (cobd (ρ.base κ).lin)) : xi (algebraMap A O) ρ T c ≠ 0 := fun e => by
  obtain ⟨L, _, _, _, _, _⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra O L) (_ : IsFractionRing O L) (_ : Algebra A L), IsScalarTower A O L :=
    ⟨FractionRing O, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  obtain ⟨z, hz⟩ := ne
  have le : tames S ⊆ tames T := Set.diff_subset_diff_left d.le
  have dt : ∀ g, (1 - ρ.base κ g).det = algebraMap A κ (1 - ρ g).det := fun g => by rw [RingHom.map_det, map_sub, map_one]; rfl
  simp only [dt] at rest
  have cyc := cycles_map ok.cyc (algebraMap O L)
  replace e := congrArg (algebraMap O L) e
  rw [map_xi, map_zero] at e
  rw [← IsScalarTower.algebraMap_eq] at e cyc
  obtain ⟨b, hb : IsSymbol _ _ _ _ b, b0, hc⟩ := (xi_eq_zero ok.rep ok.ne cyc (le hz)).1 e
  have act : ∀ {g} {a : O}, ρ.base O g = (1 + a) • 1 → ∀ x, ρ.tensor L g x = x + algebraMap O L a • x := fun {g a} h x => by
    rw [← MatRep.base_tensor (R' := O), MatRep.tensor_apply, h]; ext; simp [mvec, one_apply, add_smul]
  have uL : algebraMap O L u ≠ 0 := by simpa
  obtain ⟨b', hb', eb⟩ := exists_restrict hb le (tames_stable S)
  have b0' : b' ≠ 0 := by
    rintro rfl
    have h0 : ∀ g : F.G, b (z, g • z) = 0 := fun g => (eb z hz _ (tames_stable S g z hz)).symm
    have fix : ∀ w ∈ tames T, ∀ g : F.G, g • w = w → ρ.tensor L g (b (w, z)) = b (w, z) := fun w hw g e => by
      rw [← sub_eq_zero, ← h0 g, hb.cocycle_eq (tames_stable T) (le hz) hw, e]
    refine b0 (hb.ext (symbols A (ρ.tensor L) _ _).zero_mem (tames_stable T) (le hz) h0 fun w hw => ?_)
    obtain (m | m) | m := em (w ∈ S.set ∪ primes F.G q)
    · exact ⟨1, by rw [one_smul]; exact (eb w ⟨m, hw.2⟩ z hz).symm⟩
    · obtain ⟨i, g, hg, rfl⟩ := Set.mem_iUnion.1 m
      have e : (⟨g, hg⟩ : F.G)⁻¹ • g • (q i).w = (q i).w := inv_smul_smul g _
      have := fix _ (e ▸ tames_stable T _ _ hw) (inK F.G (q i).φ) (Bundle.φ_smul (K := F.K) (deep i))
      rw [act (hφ i), add_eq_left, smul_eq_zero_iff_right uL] at this
      exact ⟨⟨g, hg⟩⁻¹, by rw [e]; exact this⟩
    · obtain ⟨g, hg, ne⟩ := rest w hw.1 m
      refine ⟨1, ?_⟩
      rw [one_smul]
      refine fixed_eq_zero (fun e => ne ?_) (fix w hw g hg)
      rw [IsScalarTower.algebraMap_apply A O, IsFractionRing.to_map_eq_zero_iff] at e
      rw [IsScalarTower.algebraMap_apply A O, e, map_zero]
  obtain ⟨_, _, D, v, P⟩ := ok.rep.exists_presents_H1 (K := F.K) (Z := tames S) (E.complex.mono F.le) T.isLevel
    (fun g hg => tames_stable S ⟨g, hg⟩) (fun _ h => d.le h.1) ⟨z, hz⟩
  obtain ⟨s, y, hy, ha, a0⟩ := exists_prim (O := O) (κ := κ) P hb' b0'
  replace hy : ∀ (g : F.G) i, algebraMap O L (y (z, g • z) i) = s * b (z, g • z) i := fun g i => by
    rw [hy, eb z hz _ (tames_stable S g z hz)]
  replace ha := (isSymbol_base (R' := κ)).2 ha
  have co := ha.cocycle (tames_stable S) hz
  obtain ⟨x, hx⟩ : (fun (g : F.G) i => algebraMap O κ (y (z, g • z) i)) ∈ LinearMap.range (cobd (ρ.base κ).lin) := by
    refine kill ⟨⟨co.mul, co.cont, fun g ⟨w, hw, hg⟩ => ?_⟩, ⟨mem_sat.2 fun v i => ?_, ha.mem_trivialOn (tames_stable S) hz⟩,
      (Submodule.mem_iInf _).2 fun i => mem_slope.2 (funext fun j => (congrArg _ ?_).trans (map_mul (algebraMap O κ) _ _))⟩
    · by_cases m : w ∈ T
      swap; · exact co.unr g ⟨w, m, hg⟩
      obtain ⟨k, hk, ne⟩ := rest w m hw
      have := co.mul k g
      rw [show k * g = g * k from Subtype.ext ((d.deep w m (hw <| .inl ·)).commute ⟨hk, k.2⟩ ⟨w.I_le_D hg, g.2⟩), co.mul,
        MatRep.tensor_apply, rep.unr g ⟨w, (hw <| .inl ·), hg⟩, matVec_one, add_comm, add_right_inj, MatRep.base_tensor] at this
      exact fixed_eq_zero ne this.symm
    · refine (map_val (algebraMap O κ) (c v i) _).symm.trans ((congrArg _ (IsFractionRing.injective O L ?_)).trans (map_zero _))
      simp only [map_val, hy, map_zero]
      exact ((lin (c.map (algebraMap O L) v i)).map_smul s fun g => b (z, B.loc F.K v.emb g • z)).trans
        (smul_eq_zero_of_right s ((val_push (B.loc F.K v.emb) (c.map (algebraMap O L) v i) fun g => b (z, g • z)).symm.trans (hc ⟨v, i⟩)))
    · have co := hb.cocycle (tames_stable T) (le hz)
      have := co.mul (inK F.G (q i).τ) (inK F.G (q i).φ)
      rw [show inK F.G (q i).τ * inK F.G (q i).φ = inK F.G (q i).φ * inK F.G (q i).τ from Bundle.τ_mul_φ (K := F.K) (deep i),
        co.mul, act (hτ i), act (hφ i), map_mul] at this
      replace this := congrFun this j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
      refine IsFractionRing.injective O L (mul_left_cancel₀ uL ?_)
      rw [map_mul, hy, hy]; linear_combination s * this
  obtain rfl : x = 0 := (reg z hz).le fun g e => sub_eq_zero.1 ((congrFun hx g).trans (by rw [e]; exact ha.self z))
  rw [map_zero] at hx
  refine a0 (ha.ext (symbols A (ρ.base κ).lin _ _).zero_mem (tames_stable S) hz (congrFun hx.symm) fun w hw => ⟨1, ?_⟩)
  rw [one_smul]
  refine (reg w hw).le fun g e => ?_
  have := (congrFun hx g).trans (ha.cocycle_eq (tames_stable S) hz hw g)
  rw [e] at this
  exact sub_eq_zero.1 this.symm

theorem Ok.exists_twist (ok : Ok (algebraMap A O) ρ S c) (le : X ⊔ Q ≤ S)
    (bal : Bal (K := F.K) A (ρ.base κ) (pPlaces p) (sat (c.map (algebraMap O κ)))) (const : ∀ g, ρ.base κ g = 1 → ρ.base O g = 1)
    {u : A} (um : u ∈ maximalIdeal A) (u0 : algebraMap A O u ≠ 0) (hu : ∀ T, ∀ χ ∈ Gen X Q T u, ∀ g, algebraMap A κ (χ g) = 1) {θ : ℕ → A}
    (hθ : Function.Injective fun n => algebraMap A κ (θ n)) (θ0 : ∀ n, algebraMap A κ (θ n) ≠ 0)
    (irr : Submodule.span κ (Set.range (ρ.base κ)) = ⊤) {z : F.G} {l : κˣ} (hz : ρ.base κ z = l.1 • 1) (hε : eps p z = 1) (hl : l ^ 2 ≠ 1)
    (reg : ∀ w ∈ tames S, localInv (ρ.base κ).lin w = ⊥) {γ} (m : γ ∈ Tm X Q S) (γ0 : γ ≠ 0) (det : ∀ g, γ g ≠ 0 → (1 - ρ.base κ g).det ≠ 0) :
    ∃ T, S.DeepLE T ∧ ∃ χ ∈ Gen X Q T u, xi (algebraMap A O) (ρ.twist χ) T c ≠ 0 := by
  have rep := ok.rep.base κ
  replace bal := bal.union (balanced_trivialOn (S := tames S) ⟨fun g hg => tames_stable S ⟨g, hg⟩, S.isLevel.finite.subset (Set.image_mono Set.diff_subset)⟩)
    (fun _ _ _ => Place.smul_mem_pPlaces.2) Set.disjoint_sdiff_right
  rw [show pPlaces p ∪ tames S = S.set from Set.union_diff_cancel S.isLevel.pPlaces_subset] at bal
  obtain ⟨n, q, t, new, one, kill⟩ := bal.exists_kill hz hε hl irr ⟨E.complex.mono F.le, even_index F⟩ S.isLevel rep hθ θ0
  let T : F.Lev := ⟨S.set ∪ primes F.G q, Bundle.level (K := F.K) S.isLevel q⟩
  obtain ⟨R, h⟩ := exists_frees (T := T) (m.1.mono fun _ => .inl) (moves m γ0)
  have d : S.DeepLE (plus T h.set) := ⟨fun _ h => .inl (.inl h), by
    rintro w ((m | m) | m) n
    · exact (n m).elim
    · obtain ⟨i, k, hk, rfl⟩ := Set.mem_iUnion.1 m; exact (new.deep i).deep.smul hk
    · exact h.deep w m⟩
  have qT : ∀ i, (q i).w ∈ T := fun i => .inr (Bundle.mem_primes _ q i)
  have : ∀ i x y, ∃ δ ∈ Tm X Q (plus T h.set), ∀ j, (δ (inK F.G (q j).τ) = if i = j then x else 0) ∧ δ (inK F.G (q j).φ) = if i = j then y else 0 := by
    intro i x y
    obtain ⟨δ, a, b, c, v⟩ := h.coord (new.deep i) (qT i) x y
    refine ⟨δ, mem_tm_of_vanishing le a fun w hw => v w (.inl hw) (not_prime (new.not_mem i) hw), fun j => ?_⟩
    split_ifs with e
    · exact e ▸ ⟨b, c⟩
    · have v := v _ (qT j) fun ⟨g, hg, k⟩ => e (new.inj i j g hg k)
      exact ⟨v _ (Bundle.τ_smul (new.deep j)), v _ (Bundle.φ_smul (new.deep j))⟩
  choose δ mδ hδ using this
  obtain ⟨χ, mχ, hχ⟩ : ∃ χ ∈ Gen X Q (plus T h.set) u, ∀ j, (χ (inK F.G (q j).τ)).1 = 1 + u * θ (t j) ∧ (χ (inK F.G (q j).φ)).1 = 1 + u := by
    refine ⟨∏ i, pw (u * θ (t i)) (δ i 1 0) * pw u (δ i 0 1),
      prod_mem fun i _ => mul_mem (power_mem_aux (mδ ..) (dvd_mul_right ..)) (power_mem_aux (mδ ..) dvd_rfl), fun j => ?_⟩
    simp [powerCharacter_apply (mδ _ _ _), hδ, apply_ite Multiplicative.ofAdd, apply_ite (power _), power_one um, power_one (Ideal.mul_mem_right _ _ um)]
  have eq : (ρ.twist χ).base κ = ρ.base κ := by ext; simp [hu _ χ mχ]
  have tw : ∀ g, ρ.base κ g = 1 → (ρ.twist χ).base O g = algebraMap A O (χ g) • 1 := fun g e => by
    rw [← const g e]; ext; exact (algebraMap A O).map_mul _ _
  refine ⟨_, d, χ, mχ, ((ok.mono d.le).twist mχ).ne_of_slopes (κ := κ) (t := fun i => algebraMap A O (θ (t i))) d ok.ne (eq ▸ rep) new.deep u0
    (fun i => ?_) (fun i => ?_) (eq ▸ reg) (fun w a b => ?_) ?_⟩
  · rw [tw _ (rep.unr _ (Bundle.τ_mem (new.deep i) (new.not_mem i))), (hχ i).1, map_add, map_one, map_mul]
  · rw [tw _ (one i), (hχ i).2, map_add, map_one]
  · obtain ⟨g, hg, ne⟩ := not_forall₂.1 (h.ne w (Or.resolve_left a b))
    exact ⟨g, hg, eq ▸ det g ne⟩
  · simp only [eq, ← IsScalarTower.algebraMap_apply]; exact kill

end ArtinAllFields.EF.MC.Annihilation
