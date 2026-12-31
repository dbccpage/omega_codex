import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Lamination.FormalNeighbourhood.Denominators
import Gln.GaussianModel.Ramanujan.Sheaf.Regular

noncomputable section

namespace ArthurParameters.Near

open RamanujanBound Variety Filter CategoryTheory Function TensorProduct

variable {k : Type} [Field k] {X : Variety k} {M N : X.Mod} {g : X.G} {j : ℕ} {x : X.Point} {J : Ideal X.A}

def Kills (M : X.Mod) (u : X.A) (g : X.G) : ℕ → Prop
  | 0 => ∀ m ∈ M.deg g, X.toH M m = 0 → u • m = 0
  | 1 => ∀ c ∈ M.cohomologyDegreePart 0 g, ∃ m, X.toH M m = u • c
  | i + 2 => ∀ c ∈ M.cohomologyDegreePart (i + 1) g, u • c = 0

theorem kills_of_good {u : X.Form} (h : M.Good (u.deg + g)) : ∀ j, Kills M u.val g j
  | 0 => fun _ hm z => h.eq_zero (M.smul_mem u.mem hm) (Submodule.smul_mem _ _ (toH_eq_zero.1 z))
  | 1 => fun _ hc => (h.exists ((M.H 0).smul_mem u.mem hc)).imp fun _ => And.right
  | i + 2 => fun _ hc => (h.higher i).le ((M.H _).smul_mem u.mem hc)

theorem Kills.twist {u e} (h : Kills M u (g + e) j) : Kills (M.twist e) u g j := by
  obtain _ | _ | i := j
  exacts [h, fun c m => h c ((Mod.cohomologyDegreePart_twist M e _ g).le m), fun c m => h c ((Mod.cohomologyDegreePart_twist M e _ g).le m)]

theorem Kills.image {f : M ⟶ N} (onto : Surjective f.hom) {s : X.Form} (ker : ∀ m, f m = 0 → ∀ y : X.Point, ∃ a ∉ y.ideal, a • s.val • m = 0) {u}
    (h : Kills M u (s.deg + g) (j + 1)) : Kills N (u * s.val) g (j + 1) := by
  have E : X.ShortExact (M.incl f.hom.ker).hom f.hom := .of_exact Subtype.val_injective f.hom.exact_subtype_ker_map onto
  have key (i c) (hc : c ∈ (N.H i).deg g) : ∃ b ∈ (M.H i).deg (s.deg + g), X.mapH i f.hom b = s.val • c := E.exists₃ ((N.H i).smul_mem s.mem hc) (by
    rw [map_smul, ← mapH_lsmul, mapH_eq_zero]
    · rfl
    · exact Mod.apply_mem_torsion ((Mod.ker f).mul s) fun y m => (ker m.1 m.2 y).imp fun _ => .imp_right fun e => Subtype.ext e)
  obtain _ | i := j <;> intro c hc <;> obtain ⟨b, hb, e⟩ := key _ c hc
  · obtain ⟨m, q⟩ := h b hb
    exact ⟨f m, by rw [mul_smul, ← e, ← map_smul, ← q, mapH_toH]⟩
  · rw [mul_smul, ← e, ← map_smul, h b hb, map_zero]

theorem Kills.coker {f : M ⟶ N} (onto : Surjective f.hom) {u : X.Form} {v} (h : Kills (Mod.ker f) u.val g (j + 1)) (h' : Kills M v (u.deg + g) j) :
    Kills N (v * u.val) g j := by
  have E : X.ShortExact (M.incl f.hom.ker).hom f.hom := .of_exact Subtype.val_injective f.hom.exact_subtype_ker_map onto
  obtain _ | i := j
  · intro n hn z
    obtain ⟨m, hm, rfl⟩ := Mod.exists_preimage f hn (onto n)
    obtain ⟨c, hc, e⟩ := E.exists₂ (M.toH.map_mem hm) ((mapH_toH ..).trans z)
    obtain ⟨b, hb, q⟩ := Mod.exists_preimage (Mod.ker f).toH (((Mod.ker f).H 0).smul_mem u.mem hc) (h c hc)
    have := h' (u.val • m - b.1) (sub_mem (M.smul_mem u.mem hm) hb) (by
      have := congrArg (X.mapH 0 (M.incl f.hom.ker).hom) q
      rw [map_smul, e] at this
      rw [map_sub, map_smul, sub_eq_zero]; exact this.symm.trans (mapH_toH ..))
    simpa [mul_smul] using congrArg f.hom this
  have key (c) (hc : c ∈ (N.H i).deg g) := E.exists₃ ((N.H i).smul_mem u.mem hc) ((map_smul ..).trans (h _ (E.δ_mem hc)))
  obtain _ | i := i <;> intro c hc <;> obtain ⟨b, hb, e⟩ := key c hc
  · obtain ⟨m, q⟩ := h' b hb
    exact ⟨f m, by rw [mul_smul, ← e, ← map_smul, ← q, mapH_toH]⟩
  · rw [mul_smul, ← e, ← map_smul, h' b hb, map_zero]

variable (p : ℕ) in
def Tame (x : X.Point) (M : ℕ → X.Mod) (j : ℕ) : Prop :=
  ∀ a g, ∃ t : X.Form, t.val ∉ x.ideal ∧ ∀ᶠ e in atTop, Kills (M e) (t.val ^ p ^ e) (p ^ e • a + g) j

variable {p : ℕ}

theorem Tame.twist {M : ℕ → X.Mod} (h : Tame p x M j) (b : X.G) : Tame p x (fun e => (M e).twist (p ^ e • b)) j := fun a g =>
  (h (a + b) g).imp fun _ => .imp_right fun h => h.mono fun e h => .twist (by rwa [add_right_comm, ← smul_add])

theorem Tame.coker {M N P : ℕ → X.Mod} (hM : Tame p x M (j + 1)) (hN : Tame p x N j) (f : ∀ e, M e ⟶ N e) (π : ∀ e, N e ⟶ P e)
    (ex : ∀ e, Exact (f e).hom (π e).hom) (onto : ∀ e, Surjective (π e).hom) {s : X.Form} (hs : s.val ∉ x.ideal)
    (ker : ∀ e m, f e m = 0 → ∀ y : X.Point, ∃ a ∉ y.ideal, a • s.val ^ p ^ e • m = 0) : Tame p x P j := fun a g => by
  obtain ⟨u, hu, U⟩ := hM (s.deg + a) g
  obtain ⟨v, hv, V⟩ := hN ((u * s).deg + a) g
  refine ⟨v * (u * s), x.isPrime.mul_notMem hv (x.isPrime.mul_notMem hu hs), ?_⟩
  filter_upwards [U, V] with e U V
  rw [smul_add, add_assoc] at U V
  rw [Form.val_mul, mul_pow]
  refine Kills.coker (onto e) (u := (u * s) ^ p ^ e) ?_ V
  rw [Form.val_pow, Form.val_mul, mul_pow]
  exact Kills.image (M := M e) (N := Mod.ker (π e)) (f := ⟨(f e).hom.codRestrict _ (ex e).apply_apply_eq_zero, (f e).map_mem⟩) (s := s ^ p ^ e)
    (fun n => ((ex e n.1).1 n.2).imp fun _ e => Subtype.ext e) (fun m z => ker e m (congrArg Subtype.val z)) U

theorem Tame.eq_zero {M : ℕ → X.Mod} (h : Tame p x M 0) (a g) : ∃ t : X.Form, t.val ∉ x.ideal ∧ ∀ᶠ e in atTop, ∀ m ∈ (M e).deg (p ^ e • a + g),
    (∀ y : X.Point, ∃ a ∉ y.ideal, a • m = 0) → t.val ^ p ^ e • m = 0 :=
  (h a g).imp fun _ => .imp_right fun h => h.mono fun e h m hm z => h m hm <| toH_eq_zero.2 <| mem_torsion_iff_forms.2 fun y =>
    let ⟨_, n, z⟩ := z y; (M e).exists_form_smul_mem (S := ⊥) hm n z

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {d : ι → X.G} {q : κ → X.G} {r : μ → X.G} {f : ι → κ → X.A} {g : κ → μ → X.A}

theorem mem_span_smul {M : Type} [AddCommGroup M] [Module X.A M] {s : ι → X.A} {m : M} :
    m ∈ (Ideal.span (.range s) • ⊤ : Submodule X.A M) ↔ ∃ n : ι → M, ∑ i, s i • n i = m := by
  refine ⟨fun z => ?_, fun ⟨n, e⟩ => e ▸ sum_mem fun i _ => Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) trivial⟩
  refine Submodule.smul_induction_on z (fun a h m _ => ?_) fun _ _ ⟨b, h⟩ ⟨c, h'⟩ => ⟨b + c, by simp [← h, ← h', Finset.sum_add_distrib]⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 h
  exact ⟨fun i => c i • m, by simp [Finset.sum_smul, smul_smul, mul_comm]⟩

def matLin (M : Type) [AddCommGroup M] [Module X.A M] (f : ι → κ → X.A) : (ι → M) →ₗ[X.A] κ → M where
  toFun m j := ∑ i, f i j • m i
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
  map_smul' a _ := by ext; simp [Finset.smul_sum, smul_comm a]

abbrev power (M : X.Mod) (Q : ℕ) (d : ι → X.G) : X.Mod := Mod.pi fun i => M.twist (Q • d i)

def matMap (M : X.Mod) (Q : ℕ) (hf : ∀ i j, f i j ∈ X.deg (q j - d i)) : power M Q d ⟶ power M Q q :=
  ⟨matLin M fun i j => f i j ^ Q, fun h => Mod.mem_pi.2 fun j => sum_mem fun i _ => M.smul_mem' (X.pow_mem (hf i j) Q) (Mod.mem_pi.1 h i) (by module)⟩

theorem solves_of_flat (flat : X.FlatOn .univ M) {s : X.A}
    (H : ∀ r : κ → X.A, (∀ l, ∑ j, g j l * r j = 0) → ∃ b : ι → X.A, ∀ j, ∑ i, f i j * b i = s * r j) {m : κ → M} (hm : matLin M g m = 0) (y : X.Point) :
    ∃ a ∉ y.ideal, a • s • m ∈ (matLin M f).range := by
  classical
  let c (κ : Type) [Fintype κ] := piScalarRight X.A X.A M κ
  have comm (z) : c μ ((matLin X.A g).lTensor M z) = matLin M g (c κ z) := by
    induction z with
    | tmul m r => ext; simp [c, matLin, Finset.sum_smul, mul_smul]
    | add _ _ a b => simp only [map_add, a, b]
  obtain ⟨a, ha, w, e⟩ := (Point.exact_iff.1 (flat.exactOn_lTensor (.of_exact (matLin X.A g).exact_subtype_ker_map) y trivial)).2 ((c κ).symm m)
    ((c μ).injective (by rw [comm, LinearEquiv.apply_symm_apply, hm, map_zero]))
  refine ⟨a, ha, ?_⟩
  rw [smul_comm, ← (c κ).apply_symm_apply m, ← map_smul, ← e]
  clear e
  induction w with
  | add _ _ a b => simpa only [map_add, smul_add] using add_mem a b
  | tmul m r =>
    obtain ⟨b, e⟩ := H r.1 (congrFun r.2)
    exact ⟨fun i => b i • m, funext fun j => show ∑ i, f i j • b i • m = _ by simp [c, smul_smul, ← Finset.sum_smul, e]⟩

variable [X.Projective] [hp : Fact p.Prime]

theorem tendsto_large {h : X.G} (hh : X.Polarises h) (g : X.G) : Tendsto (fun e : ℕ => p ^ e • h + g) atTop X.large :=
  ((hh.tendsto_large g).comp (tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt)).congr fun _ => add_comm ..

theorem tame_power (reg : M.IsRegular) (d : ι → X.G) : Tame p x (fun e => power M (p ^ e) d) j := fun a g => by
  obtain ⟨h, hh⟩ := Projective.exists_polarises (X := X)
  obtain ⟨n, ⟨t, m, o⟩, pol⟩ := ((hh.ample x 0).and (eventually_all.2 fun i => hh.eventually (a + d i))).exists
  refine ⟨⟨_, t, m⟩, o, (eventually_all.2 fun i => (tendsto_large (p := p) (pol i) g).eventually reg).mono fun e H => ?_⟩
  exact kills_of_good (u := (⟨_, t, m⟩ : X.Form) ^ p ^ e) (Mod.good_pi.2 fun i => Mod.good_twist.2 (by convert H i using 1; rw [Form.deg_pow]; module)) j

variable [CharP k p] [PerfectField k] (flat : X.FlatOn .univ M) (reg : M.IsRegular) (smooth : IsRegularLocalRing x.Ring)

variable (p) in
include smooth in
theorem exists_syzygy (hg : ∀ j l, g j l ∈ X.deg (r l - q j)) : ∃ (n : ℕ) (d : Fin n → X.G) (f : Fin n → κ → X.A) (s : X.Form), s.val ∉ x.ideal ∧
    (∀ i j, f i j ∈ X.deg (q j - d i)) ∧ (∀ i l, ∑ j, g j l * f i j = 0) ∧ ∀ (e : ℕ) (m : κ → X.A), (∀ l, ∑ j, g j l ^ p ^ e * m j = 0) →
      ∃ b : Fin n → X.A, ∀ j, ∑ i, f i j ^ p ^ e * b i = s.val ^ p ^ e * m j := by
  obtain ⟨n, d, f, hf, top⟩ := (power X.O 1 q).exists_generators (S := (matMap X.O 1 hg).hom.ker) (IsNoetherian.noetherian _)
  have mem (m : κ → X.A) : m ∈ (matMap X.O 1 hg).hom.ker ↔ ∀ l, ∑ j, g j l * m j = 0 := funext_iff.trans (forall_congr' fun l => show ∑ j, g j l ^ 1 * m j = 0 ↔ _ by simp)
  obtain ⟨_, B, hs⟩ := x.exists_coneBasis p smooth
  refine ⟨n, (-d ·), f, B.s, hs, fun i j => X.O.mem_of_eq (Mod.mem_pi.1 (hf i) j) (by module),
    fun i => (mem _).1 (top.le (Submodule.subset_span ⟨i, rfl⟩)), fun e m z => ?_⟩
  choose b hb using fun α => (Submodule.mem_span_range_iff_exists_fun X.A).1 (top.ge ((mem fun j => (B.dual e).θ α (m j)).2 fun l => by
    simpa only [map_sum, FrobDual.θ_mul, map_zero] using congrArg ((B.dual e).θ α) (z l)))
  obtain ⟨v, hv⟩ : ∃ v : _ → X.A, ∀ a, ∑ α, (B.dual e).θ α a ^ p ^ e * v α = B.s.val ^ p ^ e * a := ⟨_, (B.dual e).sum_θ⟩
  refine ⟨fun i => ∑ α, b α i ^ p ^ e * v α, fun j => ?_⟩
  simp only [← hv, Finset.mul_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun α _ => ?_)
  rw [← congrFun (hb α) j, Finset.sum_apply, ← frob_apply X.A p e, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by change _ = (b α i * f i j) ^ p ^ e * _; ring

include flat reg smooth

theorem tame_coker (j : ℕ) : ∀ {κ μ : Type} [Fintype κ] [Fintype μ] {q : κ → X.G} {r : μ → X.G} {g : κ → μ → X.A} (hg : ∀ j l, g j l ∈ X.deg (r l - q j))
    {P : ℕ → X.Mod} (π : ∀ e, power M (p ^ e) r ⟶ P e), (∀ e, Exact (matMap M (p ^ e) hg).hom (π e).hom) → (∀ e, Surjective (π e).hom) → Tame p x P j := by
  obtain ⟨n, top⟩ := X.exists_H_eq_zero
  induction h : n + 2 - j generalizing j with
  | zero =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ j by omega)
    exact fun _ _ _ _ _ _ _ => ⟨1, x.ideal.one_notMem, .of_forall fun _ _ _ => top _ _ (by omega) _⟩
  | succ _ ih =>
    intro κ μ _ _ q r g hg P π ex onto
    obtain ⟨_, d, f, s, hs, hf, zero, H⟩ := exists_syzygy p smooth hg
    have le (e : ℕ) : (matMap M (p ^ e) hf).hom.range ≤ (matMap M (p ^ e) hg).hom.ker := by
      rintro _ ⟨m, rfl⟩
      refine funext fun l => show ∑ j, g j l ^ p ^ e • ∑ i, f i j ^ p ^ e • (m i : M) = 0 from ?_
      simp only [Finset.smul_sum, smul_smul, ← frob_apply X.A p e, ← map_mul]
      exact Finset.sum_comm.trans (Finset.sum_eq_zero fun i _ => by rw [← Finset.sum_smul, ← map_sum, zero, map_zero, zero_smul])
    refine (ih (j + 1) (by omega) hf (fun e => Mod.toQuot _ (matMap M (p ^ e) hf).hom.range) (fun _ => LinearMap.exact_map_mkQ_range _)
      fun _ => Submodule.mkQ_surjective _).coker (tame_power reg r)
      (fun e => ⟨Submodule.liftQ _ _ (le e), by rintro _ _ ⟨m, hm, rfl⟩; exact (matMap M _ hg).map_mem hm⟩) π
      (fun e m => (ex e m).trans (Iff.symm (Submodule.mkQ_surjective _).exists)) onto hs fun e => (Submodule.mkQ_surjective _).forall.2 fun m z y => ?_
    exact (solves_of_flat flat (H e) z y).imp fun _ => .imp_right (Submodule.Quotient.mk_eq_zero _).2

theorem tame_modIdeal (J : Ideal X.A) [X.Homog J] (j : ℕ) : Tame p x (fun e => M.modIdeal (J.map (X.frobenius p e).ring)) j := by
  obtain ⟨n, s, rfl⟩ := exists_forms (IsNoetherian.noetherian J)
  refine tame_coker flat reg smooth j (μ := Unit) (q := fun i => -(s i).deg) (r := 0) (g := fun i _ => (s i).val) (fun i _ => by simpa using (s i).mem)
    (fun e => ⟨Submodule.mkQ _ ∘ₗ LinearMap.proj (φ := fun _ => M) (), fun h => ⟨_, M.mem_of_eq (Mod.mem_pi.1 h ()) (by simp), rfl⟩⟩) (fun e m => ?_)
    fun _ => (Submodule.mkQ_surjective _).comp fun m => ⟨fun _ => m, rfl⟩
  refine (Submodule.Quotient.mk_eq_zero _).trans ?_
  rw [Ideal.map_span, ← Set.range_comp, mem_span_smul]
  exact exists_congr fun _ => ⟨fun e => funext fun _ => e, fun e => congrFun e ()⟩

omit flat reg in
variable (p) in
theorem exists_solves (hg : ∀ j l, g j l ∈ X.deg (r l - q j)) : ∃ (n : ℕ) (d : Fin n → X.G) (f : Fin n → κ → X.A), (∀ i j, f i j ∈ X.deg (q j - d i)) ∧
    (∀ i l, ∑ j, g j l * f i j = 0) ∧ ∀ M : X.Mod, X.FlatOn .univ M → M.IsRegular → ∀ a, ∃ t : X.Form, t.val ∉ x.ideal ∧ ∀ᶠ e in atTop, ∀ m : κ → M,
      (∀ j, m j ∈ M.deg (p ^ e • q j + a)) → (∀ l, ∑ j, g j l ^ p ^ e • m j = 0) → ∃ b : Fin n → M, ∀ j, ∑ i, f i j ^ p ^ e • b i = t.val ^ p ^ e • m j := by
  obtain ⟨n, d, f, s, hs, hf, zero, H⟩ := exists_syzygy p smooth hg
  refine ⟨n, d, f, hf, zero, fun M flat reg a => ?_⟩
  obtain ⟨t, ht, T⟩ := (tame_coker flat reg smooth 0 hf (fun e => Mod.toQuot _ (matMap M (p ^ e) hf).hom.range) (fun _ => LinearMap.exact_map_mkQ_range _)
    fun _ => Submodule.mkQ_surjective _).eq_zero s.deg a
  refine ⟨t * s, x.isPrime.mul_notMem ht hs, T.mono fun e T m hm z => ?_⟩
  obtain ⟨b, h⟩ := (Submodule.Quotient.mk_eq_zero (matMap M (p ^ e) hf).hom.range (x := t.val ^ p ^ e • s.val ^ p ^ e • m)).1 <|
    T (Submodule.Quotient.mk (s.val ^ p ^ e • m)) ⟨_, Mod.mem_pi.2 fun j => M.smul_mem' (X.pow_mem s.mem _) (hm j) (by module), rfl⟩
      fun y => (solves_of_flat flat (H e) (funext z) y).imp fun _ => .imp_right (Submodule.Quotient.mk_eq_zero _).2
  exact ⟨b, fun j => (congrFun h j).trans (by simp [mul_pow, mul_smul])⟩

omit reg smooth [PerfectField k] [X.Projective] in
theorem Tame.colon [X.Homog J] (h : Tame p x (fun e => M.modIdeal (J.map (X.frobenius p e).ring)) 0) {s : X.Form} (hs : s.val ∉ x.ideal) (a g) :
    ∃ t : X.Form, t.val ∉ x.ideal ∧ ∀ᶠ e in atTop, ∀ m ∈ M.deg (p ^ e • a + g), ∀ u,
      (∀ a, u * a ∈ J.map (X.frobenius p e).ring → s.val ^ p ^ e * a ∈ J.map (X.frobenius p e).ring) →
      u • m ∈ (J.map (X.frobenius p e).ring • ⊤ : Submodule X.A M) → t.val ^ p ^ e • m ∈ (J.map (X.frobenius p e).ring • ⊤ : Submodule X.A M) := by
  obtain ⟨t, ht, T⟩ := h.eq_zero (s.deg + a) g
  refine ⟨t * s, x.isPrime.mul_notMem ht hs, T.mono fun e T m hm u l z => ?_⟩
  rw [Form.val_mul, mul_pow, mul_smul, ← Submodule.Quotient.mk_eq_zero]
  exact T (Submodule.Quotient.mk (s.val ^ p ^ e • m)) ⟨_, M.smul_mem' (X.pow_mem s.mem _) hm (by module), rfl⟩ fun y =>
    ((flat.mono (Set.subset_univ {y})).smul_mem_colon z l).imp fun _ => .imp_right (Submodule.Quotient.mk_eq_zero _).2

end ArthurParameters.Near
