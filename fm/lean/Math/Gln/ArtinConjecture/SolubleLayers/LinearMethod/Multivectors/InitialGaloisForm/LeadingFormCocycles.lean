import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Plucker.RelaxedComplex
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.FormDefs
import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.ExpansionLemmas
noncomputable section
namespace ArtinSoluble.L.Multivectors.SeedGaloisForm.SeedLeadingForm
open Matrix Lines Filter Topology Rep
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A C α ν ι κ : Type} [CommRing A] [NormedField C] [Algebra A C] [Fintype ν] [DecidableEq ν]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {S T Z : Set (Place p)} {Q : ι → Marked p} {ℓ : ι → ν → C}

variable (C) in
def conv (𝓕 : Filter α) (o : α) : Subalgebra C (α → C) where
  carrier := {f | Tendsto f 𝓕 (𝓝 (f o))}
  mul_mem' := Tendsto.mul
  add_mem' := Tendsto.add
  algebraMap_mem' _ := tendsto_const_nhds

variable (C) in
theorem exists_germs (𝓕 : Filter α) (o : α) : ∃ (B O : Type) (_ : CommRing B) (_ : CommRing O) (k : C →+* B) (v : α → B →+* C) (π : B →+* O) (r : O →+* C),
    IsLocalHom r ∧ Function.Surjective π ∧ (∀ x a, v x (k a) = a) ∧ (∀ b, r (π b) = v o b) ∧ (∀ a b, (∀ x, v x a = v x b) → a = b) ∧
    (∀ a b, π a = π b → ∀ᶠ x in 𝓕, v x a = v x b) ∧ ∀ f : α → C, Tendsto f 𝓕 (𝓝 (f o)) ↔ ∃ b, ∀ x, v x b = f x := by
  let v (x) : conv C 𝓕 o →+* C := (Pi.evalRingHom _ x).comp (conv C 𝓕 o).val.toRingHom
  let g := ((Germ.coeRingHom 𝓕).comp (conv C 𝓕 o).val.toRingHom).prod (v o)
  refine ⟨conv C 𝓕 o, g.range, inferInstance, inferInstance, algebraMap _ _, v, g.rangeRestrict, (RingHom.snd _ _).comp g.range.subtype, ⟨fun a u => ?_⟩,
    g.rangeRestrict_surjective, fun _ _ => rfl, fun _ => rfl, fun _ _ h => Subtype.ext (funext h), fun a b h => Germ.coe_eq.1 (congrArg (·.1.1) h),
    fun f => ⟨fun h => ⟨⟨f, h⟩, fun _ => rfl⟩, fun ⟨b, h⟩ => (funext h : b.1 = f) ▸ b.2⟩⟩
  obtain ⟨a, rfl⟩ := g.rangeRestrict_surjective a
  have n : a.1 o ≠ 0 := u.ne_zero
  exact .of_mul_eq_one (g.rangeRestrict ⟨fun x => (a.1 x)⁻¹, Tendsto.inv₀ a.2 n⟩) <| Subtype.ext <| Prod.ext
    (Germ.coe_eq.2 ((Tendsto.eventually_ne a.2 n).mono fun _ => mul_inv_cancel₀)) (mul_inv_cancel₀ n)

theorem expand [CA.IsCNL A] {W : MatRep K.toSubgroup ν A} (hS : Tame K S) (hQ : IsNew K S Q) (eT : S ∪ primes K Q = T) (hW : W.IsRep A T)
    (M : GModel A W T (T \ pPlaces p) κ) (σ : Fin (Rep.half K ν) ≃ κ) {𝓕 : Filter α} (e : α → A →+* C) {o} (eo : e o = algebraMap A C)
    (he : ∀ a, Tendsto (e · a) 𝓕 (𝓝 (e o a))) (X Y : ι → A) (z : ∀ i, e o (X i) = 0 ∧ e o (Y i) = 0)
    (hτ : ∀ i x, ℓ i ᵥ* W.map (e x) (inK K (Q i).τ) = e x (1 + X i) • ℓ i) (hφ : ∀ i x, ℓ i ᵥ* W.map (e x) (inK K (Q i).φ) = e x (1 - Y i) • ℓ i)
    (hℓ : ∀ i, IsLineMat 1 (W.map (e o) (inK K (Q i).φ)) (ℓ i) 0 0) (c : κ → Chain K C ν)
    (hc : ∀ k, ∃ v ∈ pPlaces p, ∀ g ∈ (c k).support, g.1 ∈ v.D ∧ ∀ x, W.map (e x) g = 1) :
    ∃ (M' : GModel A (W.map (e o)) T (S \ pPlaces p) (Fin (Rep.half K ν) ⊕ ι)) (F : α → Finset ι → C),
      (∀ J, Tendsto (F · J) 𝓕 (𝓝 (M'.num Q ℓ (c ∘ σ) J))) ∧ ∀ᶠ x in 𝓕,
        (fromRows (M.B.map (e x)) (of fun k => PluckerModels.row M.z (fun t => (M.u t).map (e x)) (c k))).det = Expansion.form (F x) (e x ∘ X) (e x ∘ Y) := by
  subst eT
  obtain ⟨B, O, _, _, k, v, π, r, _, onto, vk, rπ, ext, germ, lim⟩ := exists_germs C 𝓕 o
  obtain ⟨j, vj⟩ : ∃ j : A →+* B, ∀ a x, v x (j a) = e x a := by
    choose j vj using fun a => (lim _).1 (he a)
    exact ⟨.mk' ⟨⟨j, ext _ _ (by simp [vj])⟩, fun _ _ => ext _ _ (by simp [vj])⟩ fun _ _ => ext _ _ (by simp [vj]), vj⟩
  have := r.domain_isLocalRing
  obtain ⟨_, al⟩ : ∃ _ : Algebra A O, ∀ a, algebraMap A O a = π (j a) := ⟨(π.comp j).toAlgebra, fun _ => rfl⟩
  have ra (a) : r (algebraMap A O a) = e o a := by rw [al, rπ, vj]
  have eig {l : ν → C} {g a} (h : ∀ x, l ᵥ* W.map (e x) g = e x a • l) : (π.comp k ∘ l) ᵥ* W.base O g = algebraMap A O a • (π.comp k ∘ l) := funext fun t => by
    simpa [vecMul, dotProduct, al] using congrArg π (ext (∑ s, k (l s) * j (W g s t)) (j a * k (l t)) fun x => by
      simpa [vk, vj, vecMul, dotProduct] using congrFun (h x) t)
  obtain ⟨M₁, h₁⟩ := PluckerModels.exists_model (W := W.base O) (M.presents.base_symbol O) M.mem (.sumCongr (.refl _) σ)
  have H := GModel.hasExpansion (ℓ := fun i => π.comp k ∘ ℓ i) (X := algebraMap A O ∘ X) (Y := algebraMap A O ∘ Y) hS hQ (hW.base O) (fun i => by
    obtain ⟨b, b1, u⟩ := (hℓ i).exists_unit
    refine ⟨(eig (hτ i)).trans (by rw [map_add, map_one]; rfl), (eig (hφ i)).trans (by rw [map_sub, map_one]; rfl), π.comp k ∘ b,
      by rw [← RingHom.map_dotProduct, b1, map_one], ?_⟩
    rw [isUnit_iff_isUnit_det, ← isUnit_map_iff r, r.map_det, ← isUnit_iff_isUnit_det, map_add, map_sub, map_one]
    convert u using 1
    ext; simp [ra, z, vecMulVec_apply, rπ, vk]) M₁ ⟨r, fun a => eo ▸ ra a⟩ fun i => ⟨(ra _).trans (z i).1, (ra _).trans (z i).2⟩
  rw [show (W.base O).map r = W.map (e o) by ext; exact ra _] at H
  obtain ⟨M', H⟩ := H
  obtain ⟨s, F, u, E, hF⟩ := H (fun t => ((c (σ t)).map k).map π) fun t => by
    obtain ⟨w, hw, h⟩ := hc (σ t)
    have h (g) (m : g ∈ (((c (σ t)).map k).map π).support) := h g (Finsupp.support_mapRange (Finsupp.support_mapRange m))
    refine Submodule.subset_span ⟨w, hw, fun g m => (h g m).1, Finset.sum_eq_zero fun g m => ?_⟩
    have : W.base O g = W.base O 1 := Matrix.ext fun a b => (al _).trans <| .trans (congrArg π <| ext _ _ fun x => by
      rw [vj, vj]; exact congrFun₂ (((h g m).2 x).trans (W.map (e x)).map_one.symm) a b) (al _).symm
    simp only [this, map_one, sub_self, vecMul_zero]
  obtain ⟨t, ht⟩ := (isUnit_of_map_unit r s u).exists_left_inv
  choose G hG using fun J => onto (t * F J)
  refine ⟨M', fun x J => v x (G J), fun J => ?_, (germ (fromRows (M.B.map j) (of fun t => PluckerModels.row M.z (fun t => (M.u t).map j) ((c t).map k))).det
    (Expansion.form G (j ∘ X) (j ∘ Y)) ?_).mono fun x h => ?_⟩
  · convert (lim _).2 ⟨G J, fun _ => rfl⟩ using 2
    rw [← rπ, hG, map_mul, hF, ← mul_assoc, ← map_mul, ht, map_one, one_mul]
    congr 1 <;> ext <;> simp [Chain.map, rπ, vk]
  · rw [π.map_det, ← h₁ (fun t => ((c (σ t)).map k).map π), ← one_mul (M₁.det _), ← ht, mul_assoc, E, Expansion.map_form, Expansion.mul_form]
    · simp only [hG, Function.comp_def, al]
    rw [show ⇑(algebraMap A O) = _ from funext al]
    exact ⟨fun i => rfl, fun N _ _ x _ i => congrArg (dot · x) (PluckerModels.row_map (z := M.z) (u := fun t => (M.u t).map j) π ((c (σ i)).map k)).symm⟩
  · simp only [RingHom.map_det, Expansion.map_form, Function.comp_apply, vj] at h
    have row (i) := PluckerModels.row_map (z := M.z) (u := fun t => (M.u t).map j) (v x) ((c i).map k)
    have ec (i) : ((c i).map k).map (v x) = c i := by ext; simp [Chain.map, vk]
    have ej : v x ∘ j = e x := funext (vj · x)
    simp only [ec, Matrix.map_map, ej] at row
    rw [RingHom.mapMatrix_apply, fromRows_map, Matrix.map_map, ej] at h
    simp only [row]
    exact h

variable {W : MatRep K.toSubgroup ν C}

def co (M : GModel A W T Z κ) (x : Fin M.n ⊕ κ → C) (g : K.toSubgroup) : ν → C := M.u (M.z, g • M.z) *ᵥ x

theorem co_mem (hZ : IsStable K Z) (M : GModel A W T Z κ) {x} (h : M.B *ᵥ x = 0) : co M x ∈ W.selmerCocyclesTrivialOn A T Z :=
  have b : IsSymbol _ _ _ _ _ := (M.presents C).mapsTo h
  ⟨b.cocycle (fun g => hZ g g.2) M.mem, b.mem_trivialOn (fun g => hZ g g.2) M.mem⟩

theorem co_inj (hZ : IsStable K Z) (inv : ∀ w ∈ Z, ∃ a g : K.toSubgroup, g • a • w = a • w ∧ IsUnit (W g - 1)) (M : GModel A W T Z κ) {x}
    (h : M.B *ᵥ x = 0) {t} (e : ∀ g, co M x g = W g *ᵥ t - t) : x = 0 := by
  have b : IsSymbol _ _ _ _ _ := (M.presents C).mapsTo h
  have eqv (g : K.toSubgroup) {w} (m : w ∈ Z) : M.u (M.z, g • w) *ᵥ x + t = W g *ᵥ (M.u (M.z, w) *ᵥ x + t) := by
    have h := b.add _ M.mem (g • M.z) (hZ g g.2 _ M.mem) (g • w) (hZ g g.2 _ m)
    have k := b.equiv g M.z w
    simp only [MatRep.tensor_apply, matVec_eq_mulVec] at h k
    rw [← h, k, ← co, e, mulVec_add]; abel
  have z (w) (m : w ∈ Z) : M.u (M.z, w) *ᵥ x = -t := by
    obtain ⟨a, g, f, u⟩ := inv w m
    have m : a • w ∈ Z := hZ a a.2 _ m
    rw [eq_neg_iff_add_eq_zero, ← inv_smul_smul a w, eqv _ m, show M.u (M.z, a • w) *ᵥ x + t = 0 from mulVec_injective_of_isUnit u (by
      rw [sub_mulVec, ← eqv g m, f]; simp), mulVec_zero]
  refine (M.presents C).injOn h (mulVec_zero _) (funext fun ⟨w, w'⟩ => .trans ?_ (mulVec_zero _).symm)
  by_cases m : w ∈ Z ∧ w' ∈ Z
  · simpa [z _ m.1, z _ m.2] using b.add _ M.mem _ m.1 _ m.2
  · exact b.zero _ _ m

theorem exists_cocycles (hZ : IsStable K Z) (inv : ∀ w ∈ Z, ∃ a g : K.toSubgroup, g • a • w = a • w ∧ IsUnit (W g - 1)) (M : GModel A W T Z (κ ⊕ ι))
    (c : κ → Chain K C ν) {P : _ → Prop} (hP : ∀ h ∈ W.selmerCocyclesTrivialOn A T Z, (∀ k, ((c k).sum fun g a => a ⬝ᵥ h g) = 0) → P h) :
    (∃ (u : C) (h : ι → _), (∀ i, P (h i)) ∧ M.num Q ℓ c = u • Crys.minors Q ℓ h) ∧
    ∀ J, (∀ h, P h → (∀ i, sf K.toSubgroup Q ℓ h (Charts.sel J i) = 0) → ∃ t, ∀ g, h g = W g *ᵥ t - t) → M.num Q ℓ c J ≠ 0 := by
  let e := Equiv.sumAssoc (Fin M.n) κ ι
  obtain ⟨N, d, top, low, ker⟩ : ∃ N : Finset ι → Matrix _ _ C, (∀ J, M.num Q ℓ c J = (N J).det) ∧ (∀ J J' k, N J (e (.inl k)) = N J' (e (.inl k))) ∧
      (∀ J x i, sf K.toSubgroup Q ℓ (co M x) (Charts.sel J i) = (N J *ᵥ x) (e (.inr i))) ∧ ∀ J x, (∀ k, (N J *ᵥ x) (e (.inl k)) = 0) → M.B *ᵥ x = 0 ∧ P (co M x) := by
    refine ⟨_, fun J => rfl, fun _ _ => Sum.rec (fun _ => rfl) fun _ => rfl, fun J x i => ?_, fun J x h => ?_⟩
    · change _ = PluckerModels.row M.z M.u (.single _ _) ⬝ᵥ x
      rw [PluckerModels.row_single, ← dotProduct_mulVec, Charts.sel]; split_ifs <;> rfl
    have b : M.B *ᵥ x = 0 := funext fun k => h (.inl k)
    exact ⟨b, hP _ (co_mem hZ M b) fun k => (PluckerModels.dot_row (z := M.z) (u := M.u) (c k) x).symm.trans (h (.inr k))⟩
  refine ⟨?_, fun J h z => ?_⟩
  · obtain z | ⟨J, n⟩ := forall_or_exists_not (M.num Q ℓ c · = 0)
    · exact ⟨0, _, fun _ => (ker ∅ 0 (by simp)).2, by ext; simp [z]⟩
    obtain ⟨V, hV⟩ := ((isUnit_iff_isUnit_det _).2 (Ne.isUnit (d J ▸ n))).exists_right_inv
    refine ⟨(N J).det, fun i => co M (V · (e (.inr i))), fun i => (ker J _ fun k => (congrFun₂ hV _ _).trans (one_apply_ne (by simp))).2, funext fun J' => ?_⟩
    have row (k j) : (N J' * V) (e (.inl k)) j = (1 : Matrix _ _ C) (e (.inl k)) j := by rw [← hV, mul_apply, mul_apply, top J' J]
    have : (N J' * V).det = Crys.minors Q ℓ (fun i => co M (V · (e (.inr i)))) J' := by
      rw [← det_submatrix_equiv_self e, Crys.minors, ← one_mul (det (of _)), ← det_one (n := Fin M.n ⊕ κ), ← det_fromBlocks_zero₁₂ _ ((N J' * V).submatrix e e).toBlocks₂₁]
      congr 1; ext (i | i) (j | j)
      exacts [by simp [row, one_apply], by simp [row], rfl, (low ..).symm]
    rw [Pi.smul_apply, ← this, smul_eq_mul, det_mul, mul_left_comm, ← det_mul, hV, det_one, mul_one, d]
  obtain ⟨x, n, hx⟩ := exists_mulVec_eq_zero_iff.2 (d J ▸ z)
  obtain ⟨b, s⟩ := ker J x fun _ => congrFun hx _
  obtain ⟨t, ht⟩ := h _ s fun i => (low ..).trans (congrFun hx _)
  exact n (co_inj hZ inv M b ht)

end ArtinSoluble.L.Multivectors.SeedGaloisForm.SeedLeadingForm
