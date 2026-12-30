import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.JoinDefs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.AdelicLine.Line
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.Monic.Multiplicativity
noncomputable section
namespace ArtinAllFields.SphereSpectrum.EisensteinKronecker₂.AdelicCharacters₂
open ArtinSoluble.Z.K (Af Pl idem cob cob_map)
open Kron PerfectRings PerfectRings.FayIdentity
open Kron.MonicAffineCocycles (tor sumRat pt_sumRat)

variable {E J J₁ J₂ k : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J] [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂]
  [Field k] {P : Set (Pl E)} {χ : Eˣ →* k} {n : ℕ} {U : Set (J → Af E)}

variable (P U) in
def fix : AddSubmonoid (Kron.Rat E J) where
  carrier := {t | t.1 = 0 ∧ (pt P t + ·) '' U = U}
  zero_mem' := by simp
  add_mem' {s t} a b := ⟨by simp [a.1, b.1], by
    simpa only [Set.image_image, pt_add, add_assoc] using (congrArg ((pt P s + ·) '' ·) b.2).trans a.2⟩

def base (t : fix P U) : Vx E J := ((1, ⊤), t.1)

theorem allowed_base (s : List (fix P U)) : (aff J P χ).allowed (s.map base) :=
  List.forall_mem_map.2 fun a _ => List.forall_mem_map.2 fun b _ => by simp [along, base, a.2.1, b.2.1]

variable (P n) in
def IsNonzeroOnSomeTorus (c : List (Vx E J) → Set (J → Af E) → k) : Prop := ∃ U, IsTest .univ U ∧ ∃ t : Fin n → fix P U, tor (fun s => c (s.map base) U) t ≠ 0

theorem IsNonzeroOnSomeTorus.prod (e : J₁ ⊕ J₂ ≃ J) {c₁ c₂} {c : List (Vx E J) → Set (J → Af E) → k} (z₁ : (aff J₁ P χ).IsCocycle 1 c₁)
    (z₂ : (aff J₂ P χ).IsCochain c₂) (prod : (aff J₁ P χ).IsProd (aff J₂ P χ) 1 c₁ c₂ c (sumVertex e) (sumVec e)) (h₁ : IsNonzeroOnSomeTorus P 1 c₁) (h₂ : IsNonzeroOnSomeTorus P n c₂) :
    IsNonzeroOnSomeTorus P (n + 1) c := by
  obtain ⟨U₁, T₁, t₁, e₁⟩ := h₁
  obtain ⟨U₂, T₂, t₂, e₂⟩ := h₂
  obtain ⟨u, h, hh, eq⟩ := prod
  have top : sumLinearVertex (K := E) e ((1, ⊤), (1, ⊤)) = (1, ⊤) := Prod.ext (Units.ext (by simp [sumLinearVertex, directSumGL])) (by simp [sumLinearVertex])
  obtain ⟨f, hf⟩ : ∃ f : fix P U₁ × fix P U₂ →+ fix P (sumVec e '' U₁ ×ˢ U₂), ∀ t, (f t).1 = sumRat e (t.1.1, t.2.1) := by
    refine ⟨((sumRat e).comp ((fix P U₁).subtype.prodMap (fix P U₂).subtype)).codRestrict _ fun t => ⟨?_, ?_⟩, fun _ => rfl⟩
    · change sumVec e (t.1.1.1, t.2.1.1) = 0
      simp [t.1.2.1, t.2.2.1, sumVec]
    · conv_rhs => rw [← congrArg₂ (· ×ˢ ·) t.1.2.2 t.2.2.2]
      simp only [Set.prod_image_image_eq, Set.image_image, AddMonoidHom.comp_apply, pt_sumRat, ← MonicAffineCocycles.sumVec_add]; rfl
  refine ⟨sumVec e '' U₁ ×ˢ U₂, (T₁.prod T₂).image (MonicAffineCocycles.sumHomeo e _) (Set.mapsTo_univ _ _), f ∘ Fin.cons (t₁ 0, 0) fun i => (0, t₂ i), ?_⟩
  have ok (s : List (fix P U₁ × fix P U₂)) : ((aff J₁ P χ).prod (aff J₂ P χ)).allowed (s.map (Prod.map base base)) :=
    ⟨by simpa only [List.map_map, Prod.map_fst'] using allowed_base (χ := χ) (s.map Prod.fst),
      by simpa only [List.map_map, Prod.map_snd'] using allowed_base (χ := χ) (s.map Prod.snd)⟩
  have key (s : List (fix P U₁ × fix P U₂)) : c ((s.map f).map base) (sumVec e '' U₁ ×ˢ U₂) =
      (u : ℤ) * (c₁ (((s.take 2).map Prod.fst).map base) U₁ * c₂ (((s.drop 1).map Prod.snd).map base) U₂) +
        cob (fun s => h (s.map (Prod.map base base)) (U₁ ×ˢ U₂)) s := by
    have : base ∘ f = sumVertex e ∘ Prod.map base base := funext fun t => Prod.ext top.symm (hf t)
    simpa only [List.map_map, this, cob_map, ← List.map_take, ← List.map_drop, Prod.map_fst', Prod.map_snd', mul_assoc] using eq _ _ _ (ok s) T₁ T₂
  rw [MonicAffineCocycles.tor_map]
  simp only [key]
  rw [MonicAffineCocycles.tor_add, MonicAffineCocycles.tor_mul, MonicAffineCocycles.tor_cob,
    MonicAffineCocycles.tor_cup (c := fun s : List (fix P U₁) => c₁ (s.map base) U₁) (c' := fun s : List (fix P U₂) => c₂ (s.map base) U₂)]
  · rw [tor, MonicAffineCocycles.kuhn_one, Finset.sum_empty, Finset.sum_singleton] at e₁
    rw [add_zero]
    exact mul_ne_zero (u.isUnit.map (Int.castRingHom k)).ne_zero (mul_ne_zero e₁ e₂)
  · simpa [cob] using z₁.closed _ _ (allowed_base (U := U₁) [0, 0, 0]) T₁
  · intro g s
    rw [← z₂.sym _ (.inr ⟨g.1, rfl⟩) _ _ (allowed_base s) T₂]
    simp only [one_mul, g.2.2, List.map_map]; rfl
  · have left (g : fix P U₁) (s : List (fix P U₁ × fix P U₂)) :
        h ((s.map ((g, 0) + ·)).map (Prod.map base base)) (U₁ ×ˢ U₂) = h (s.map (Prod.map base base)) (U₁ ×ˢ U₂) := by
      rw [← hh.sym _ (.inl ⟨_, .inr ⟨g.1, rfl⟩, rfl⟩) _ _ (ok s) (T₁.prod T₂)]
      simp only [one_mul, Set.prodMap_image_prod, Set.image_id, g.2.2, List.map_map]
      exact congrArg (h · _) (List.map_congr_left fun t _ => Prod.ext rfl (congrArg base (zero_add t.2)))
    intro g s
    rw [← left g.1 s, ← hh.sym _ (.inr ⟨_, .inr ⟨g.2.1, rfl⟩, rfl⟩) _ _ (ok (s.map ((g.1, 0) + ·))) (T₁.prod T₂)]
    simp only [one_mul, Set.prodMap_image_prod, Set.image_id, g.2.2.2, List.map_map]
    exact congrArg (h · _) (List.map_congr_left fun t _ => Prod.ext rfl (congrArg (fun x => base (g.2 + x)) (zero_add t.2).symm))

variable {p : ℕ} (κ : Kron p 1 P χ)

theorem nz_all [CharP k p] (one : ∃ (a : Unit → E) (U : _), IsTest .univ U ∧ (pt P (0, a) + ·) '' U = U ∧ κ.c Unit [((1, ⊤), 0), ((1, ⊤), 0, a)] U ≠ 0)
    (h : Fintype.card J = n) : IsNonzeroOnSomeTorus P n (κ.c J) := by
  induction n generalizing J with
  | zero =>
    have := Fintype.card_eq_zero_iff.1 h
    have m := κ.monic J
    rw [h, zero_mul] at m
    obtain ⟨t, U, tU, _, e⟩ := m
    rw [CharP.cast_eq_zero, zero_dvd_iff, sub_eq_zero, MonicAffineCocycles.kuhn_zero, Subsingleton.elim (⊥ : Submodule E (J → E)) ⊤] at e
    exact ⟨U, tU, 0, by rw [tor, MonicAffineCocycles.kuhn_zero]; exact e.trans_ne one_ne_zero⟩
  | succ n ih =>
    obtain ⟨a, U, tU, ha, ne⟩ := one
    have e : Unit ⊕ Fin n ≃ J := Fintype.equivOfCardEq (by simp [h, add_comm])
    refine .prod e (κ.cocycle Unit) (κ.cocycle _).1 (κ.prod _ _ _ e) ⟨U, tU, fun _ => ⟨(0, a), rfl, ha⟩, ?_⟩ (ih (Fintype.card_fin n))
    rw [tor, MonicAffineCocycles.kuhn_one, Finset.sum_empty, Finset.sum_singleton]
    exact ne

variable (J P) in
def xl : (J → Af E) ≃ₜ (J → half P) × (J → half Pᶜ) where
  toEquiv := (Equiv.piCongrRight fun _ => (sp P).toEquiv).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  continuous_toFun := (Continuous.piMap fun _ => AdelicHalfLine.continuous_halfLine P).prodMk (Continuous.piMap fun _ => AdelicHalfLine.continuous_halfLine Pᶜ)
  continuous_invFun := continuous_pi fun i => (sp P).symm.continuous.comp ((continuous_apply i).prodMap (continuous_apply i))

lemma xl_eq_pair_hl (y) : xl J P y = (fun i => hl P (y i), fun i => hl Pᶜ (y i)) := rfl

lemma lineCoordinate_translate (v : J → E) (y) : xl J P (pt P (0, v) + y) = xl J P y + (0, line (half Pᶜ) v 1) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [xl_eq_pair_hl, hl_pt_eq_fst_smul, hl_compl_pt_eq_snd_smul, line_apply, add_comm]

lemma xl_act_eq_prodMap_mat (γ : GL J E) (y) : xl J P (act P γ y) = Prod.map (mat (half P) γ⁻¹.val.transpose) (mat (half Pᶜ) γ.val) (xl J P y) :=
  Prod.ext (funext (hl_act_eq_sum_inv P γ y)) (funext (hl_compl_act_eq_sum P γ y))

def vx (a : TwistedAffineMap (.id (GL J E))) : Vx E J := ((a.γ, ⊤), 0, a.v)

lemma allowed_map_vertex₂ (s : List (TwistedAffineMap (.id (GL J E)))) : (aff J P χ).allowed (s.map vx) :=
  List.forall_mem_map.2 fun a _ => List.forall_mem_map.2 fun b _ => by simp [along, vx]

variable [TopologicalSpace k] [DiscreteTopology k]

lemma I_deg (s : List (TwistedAffineMap (.id (GL J E)))) (h : s.length ≠ Fintype.card J + 1) {Ψ} (hΨ : IsSch Ψ) : I κ (xl J P) (s.map vx) Ψ = 0 :=
  schwartz_ext_indicator _ 0 hΨ fun U t => (I_ind κ _ (allowed_map_vertex₂ s) t).trans (congrFun ((κ.cocycle J).deg _ (by simpa using h)) _)

lemma I_zero (s : List (TwistedAffineMap (.id (GL J E)))) {Ψ Φ} (hΨ : IsSch Ψ) (hΦ : IsSch Φ) (h : ∀ l, Ψ (0, l) = Φ (0, l)) :
    I κ (xl J P) (s.map vx) Ψ = I κ (xl J P) (s.map vx) Φ := by
  rcases s with _ | ⟨a, s⟩
  · rw [I_deg κ [] (by simp) hΨ, I_deg κ [] (by simp) hΦ]
  refine I_supp κ _ (allowed_map_vertex₂ _) hΨ hΦ fun y hy => ?_
  rw [xl_eq_pair_hl, show (fun i => hl P (y i)) = 0 from funext fun i => Subtype.ext ?_, h]
  have := (hy (vx a) (by simp)).1 (Pi.single i 1) (List.forall_mem_map.2 (List.forall_mem_map.2 fun _ _ => trivial))
  show idem P * y i = 0
  simpa [mul_sub, pt_x, vx] using this

theorem exists_tr (nz : IsNonzeroOnSomeTorus P (Fintype.card J) (κ.c J)) :
    ∃ tr, IsTr (𝔟 := half Pᶜ) (J := J) (χ.comp Matrix.GeneralLinearGroup.det⁻¹) (Fintype.card J) tr := by
  obtain ⟨c, c1, c2⟩ : ∃ c : ((J → half Pᶜ) → k) →ₗ[k] (J → half P) × (J → half Pᶜ) → k, (∀ φ, IsSch φ → IsSch (c φ)) ∧ ∀ φ l, c φ (0, l) = φ l := by
    obtain ⟨L, hL, _⟩ := Tate.large (U := J → half P) ∅ isCompact_empty
    exact ⟨.pi fun z => cs k L 0 z.1 • LinearMap.proj z.2, fun φ h => by exact (isSch_cs hL 0).prod h, fun φ l => by simp [cs_zero (zero_mem L)]⟩
  have key (s : List (TwistedAffineMap (.id (GL J E)))) {Ψ} (h : IsSch Ψ) : I κ (xl J P) (s.map vx) Ψ = I κ (xl J P) (s.map vx) (c fun l => Ψ (0, l)) :=
    I_zero κ s h (c1 _ (h.comp (Prod.mk 0) Prod.snd)) fun l => by rw [c2]
  refine ⟨fun s => I κ (xl J P) (s.map vx) ∘ₗ c, fun s h φ hφ => I_deg κ s h (c1 φ hφ), fun a s φ hφ => ?_, fun s φ hφ => ?_, ?_⟩
  · have S := schwartz_translate (c1 φ hφ) (0, line (half Pᶜ) a.v 1)
    have e := I_act κ (xl J P) (allowed_map_vertex₂ s) S a.γ _ (xl_act_eq_prodMap_mat a.γ)
    have v : ((s.map vx).map (Prod.map (actVx a.γ) (actRat a.γ))).map (Prod.map id (((0, a.v) : Kron.Rat E J) + ·)) = (s.map (a * ·)).map vx := by
      simp [vx, actVx, actRat, LinearMap.range_eq_top.2 (show Function.Surjective a.γ.val.mulVecLin from mulVec_surj a.γ)]
    rw [I_tr κ _ (allowed_sym (allowed_map_vertex₂ s) (.inl ⟨a.γ, rfl⟩)) (c1 φ hφ) (0, a.v) (· + (0, line (half Pᶜ) a.v 1)) (lineCoordinate_translate a.v), v,
      key s (schwartz_comp_closedEmbedding S (homeo_conj (xl J P) (actHomeo P a.γ).isHomeomorph (xl_act_eq_prodMap_mat a.γ)).isClosedEmbedding)] at e
    simp only [Prod.map_apply, map_zero, Prod.mk_add_mk, add_zero, c2, add_comm _ (line _ _ _)] at e
    rw [LinearMap.comp_apply, LinearMap.comp_apply, e, ← mul_assoc, MonoidHom.comp_apply, ← map_mul, MonoidHom.inv_apply, inv_mul_cancel, map_one, one_mul]
  · exact (RestrictionOfScalars.cob_map vx (I κ (xl J P) · (c φ)) s).symm.trans (I_closed κ _ (allowed_map_vertex₂ s) (c1 φ hφ))
  · obtain ⟨U, tU, t, ne⟩ := nz
    have tV := test_pre (xl J P).symm.isHomeomorph tU
    have emb : Topology.IsClosedEmbedding fun l : J → half Pᶜ => ((0 : J → half P), l) :=
      Function.LeftInverse.isClosedEmbedding (f := Prod.snd) (fun _ => rfl) continuous_snd (by fun_prop)
    have ht (a : fix P U) : a.1 = (0, a.1.2) := Prod.ext a.2.1 rfl
    refine ⟨fun i => (t i).1.2, _, ⟨emb.isCompact_preimage tV.compact, tV.isOpen.preimage emb.continuous, Set.subset_univ _⟩, fun i l => ?_, ?_⟩
    · have : (xl J P).symm (0, l + line (half Pᶜ) (t i).1.2 1) = pt P (t i).1 + (xl J P).symm (0, l) := by
        rw [Homeomorph.symm_apply_eq, ht (t i), lineCoordinate_translate]; simp
      simp only [Set.mem_preimage, this]
      exact (Set.ext_iff.1 (t i).2.2 _).symm.trans (add_right_injective _).mem_set_image
    · have e (s) := (key s (schwartz_indicator tV)).symm.trans (I_ind κ _ (allowed_map_vertex₂ s) tV)
      rw [show xl J P ⁻¹' ((xl J P).symm ⁻¹' U) = U from (xl J P).toEquiv.preimage_symm_preimage U] at e
      refine ne_of_eq_of_ne ((congrArg (kuhn · _) (funext e)).trans ?_) ne
      rw [tor, MonicAffineCocycles.kuhn_map (κ.c J · U), MonicAffineCocycles.kuhn_map (κ.c J · U)]
      refine congrArg _ (funext fun T => Prod.ext rfl (Eq.trans ?_ (ht _).symm))
      simp [vx, Prod.snd_sum]

end ArtinAllFields.SphereSpectrum.EisensteinKronecker₂.AdelicCharacters₂
