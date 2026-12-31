import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RankOneLaplace
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
open scoped ArtinAllFields.EF.An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}

variable [Algebra (Z2 p) R]


section AppAlg
variable {R' G' ι' : Type} [CommRing R']

theorem alt_app_eq {fI : Fintype ι'} {dA : DecidableEq ι'} (Δ : (ι' → G') → R') (c : ι' → G' →₀ R') (s : ι' → Finset G')
    (hs : ∀ i, (c i).support ⊆ s i) : @ArtinSoluble.C.Gal.app R' G' ι' _ fI dA Δ c = ∑ g ∈ Fintype.piFinset s, (∏ i, c i (g i)) * Δ g := by
  unfold ArtinSoluble.C.Gal.app
  refine Finset.sum_subset (Fintype.piFinset_subset _ _ hs) fun g _ hg => ?_
  rw [Fintype.mem_piFinset] at hg
  simp only [not_forall] at hg
  obtain ⟨i, hi⟩ := hg
  exact mul_eq_zero_of_left (Finset.prod_eq_zero (f := fun k => c k (g k)) (Finset.mem_univ i) (Finsupp.notMem_support_iff.1 hi)) _

theorem alt_prod_update {fI : Fintype ι'} {dI : DecidableEq ι'} (c : ι' → G' →₀ R') (i : ι') (v : G' →₀ R') (g : ι' → G') :
    ∏ k, (@Function.update _ _ dI c i v k) (g k) = v (g i) * ∏ k ∈ Finset.univ.erase i, c k (g k) := by
  classical
  have : ∀ k, (@Function.update _ _ dI c i v k) (g k) = @Function.update _ _ dI (fun k => c k (g k)) i (v (g i)) k := by
    intro k
    by_cases h : k = i
    · subst h; simp only [Function.update_self]
    · simp only [Function.update_of_ne h]
  simp_rw [this]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun k hk => Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _

theorem alt_app_add {fI : Fintype ι'} {dA dI : DecidableEq ι'} (Δ : (ι' → G') → R') (c : ι' → G' →₀ R') (i : ι') (a b : G' →₀ R') :
    @ArtinSoluble.C.Gal.app R' G' ι' _ fI dA Δ (@Function.update _ _ dI c i (a + b)) =
      @ArtinSoluble.C.Gal.app R' G' ι' _ fI dA Δ (@Function.update _ _ dI c i a) + @ArtinSoluble.C.Gal.app R' G' ι' _ fI dA Δ (@Function.update _ _ dI c i b) := by
  classical
  set s : ι' → Finset G' := fun k => (c k).support ∪ a.support ∪ b.support ∪ (a + b).support
  have sub : ∀ v : G' →₀ R', v.support ⊆ a.support ∪ b.support ∪ (a + b).support → ∀ k, (@Function.update _ _ dI c i v k).support ⊆ s k := by
    intro v hv k
    by_cases h : k = i
    · subst h; rw [Function.update_self]; intro x hx
      have := hv hx; simp only [s, Finset.mem_union] at this ⊢; tauto
    · rw [Function.update_of_ne h]; intro x hx; simp only [s, Finset.mem_union]; tauto
  have sa := sub a (fun x hx => by simp only [Finset.mem_union]; tauto)
  have sb := sub b (fun x hx => by simp only [Finset.mem_union]; tauto)
  have sab := sub (a + b) (fun x hx => by simp only [Finset.mem_union]; tauto)
  rw [alt_app_eq Δ _ _ sa, alt_app_eq Δ _ _ sb, alt_app_eq Δ _ _ sab, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [alt_prod_update, alt_prod_update, alt_prod_update, Finsupp.add_apply]; ring

theorem alt_app_smul {fI : Fintype ι'} {dA dI : DecidableEq ι'} (Δ : (ι' → G') → R') (c : ι' → G' →₀ R') (i : ι') (r : R') (a : G' →₀ R') :
    @ArtinSoluble.C.Gal.app R' G' ι' _ fI dA Δ (@Function.update _ _ dI c i (r • a)) = r * @ArtinSoluble.C.Gal.app R' G' ι' _ fI dA Δ (@Function.update _ _ dI c i a) := by
  classical
  set s : ι' → Finset G' := fun k => (c k).support ∪ a.support
  have sub : ∀ v : G' →₀ R', v.support ⊆ a.support → ∀ k, (@Function.update _ _ dI c i v k).support ⊆ s k := by
    intro v hv k
    by_cases h : k = i
    · subst h; rw [Function.update_self]; intro x hx; have := hv hx; simp only [s, Finset.mem_union]; tauto
    · rw [Function.update_of_ne h]; intro x hx; simp only [s, Finset.mem_union]; tauto
  rw [alt_app_eq Δ _ _ (sub _ Finsupp.support_smul), alt_app_eq Δ _ _ (sub a le_rfl), Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [alt_prod_update, alt_prod_update, Finsupp.smul_apply, smul_eq_mul]; ring

theorem alt_app_eq_zero {fI : Fintype ι'} {dA : DecidableEq ι'} (Δ : (ι' → G') → R') (swap : ∀ g i i', i ≠ i' → Δ (g ∘ Equiv.swap i i') = -Δ g)
    (eq0 : ∀ g i i', i ≠ i' → g i = g i' → Δ g = 0) (c : ι' → G' →₀ R') {i i' : ι'} (hc : c i = c i') (ne : i ≠ i') :
    @ArtinSoluble.C.Gal.app R' G' ι' _ fI dA Δ c = 0 := by
  set s : ι' → Finset G' := fun _ => Finset.univ.biUnion fun k => (c k).support
  rw [alt_app_eq Δ c s fun k x hx => Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hx⟩]
  have hc' : ∀ k, c (Equiv.swap i i' k) = c k := by
    intro k
    rcases eq_or_ne k i with rfl | h1
    · rw [Equiv.swap_apply_left, hc]
    rcases eq_or_ne k i' with rfl | h2
    · rw [Equiv.swap_apply_right, hc]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine Finset.sum_involution (fun g _ => g ∘ Equiv.swap i i') (fun g _ => ?_) (fun g _ hne heq => ?_)
    (fun g hg => ?_) (fun g _ => ?_)
  · rw [swap g i i' ne]
    have : ∏ k, c k ((g ∘ Equiv.swap i i') k) = ∏ k, c k (g k) := by
      rw [← Equiv.prod_comp (Equiv.swap i i')]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp only [Function.comp_apply, Equiv.swap_apply_self, hc']
    rw [this]; ring
  · apply hne
    have : g i = g i' := by
      have := congrFun heq i'
      simpa [Function.comp_apply, Equiv.swap_apply_right] using this
    rw [eq0 g i i' ne this, mul_zero]
  · rw [Fintype.mem_piFinset] at hg ⊢
    intro k; exact hg _
  · funext k; simp [Function.comp_apply, Equiv.swap_apply_self]
end AppAlg

section GalForm
variable {Λ' : Type} [CommRing Λ'] {ιg : Type} [Fintype ιg] [DecidableEq ιg]

theorem alt_gal_swap {ρ : MatRep F.G ιg Λ'} {S' : F.Lev} {Δ : (MC.Idx B F ιg → F.G × ιg) → Λ'} (hΔ : MC.IsGal ρ S' Δ)
    (g : MC.Idx B F ιg → F.G × ιg) (i i' : MC.Idx B F ιg) (ne : i ≠ i') : Δ (g ∘ Equiv.swap i i') = -Δ g := by
  obtain ⟨z, -, n, D, w, -, e⟩ := hΔ
  rw [e, e]
  have : D.fromRows (.of fun k => w (z, ((g ∘ Equiv.swap i i') k).1 • z) ((g ∘ Equiv.swap i i') k).2) =
      (D.fromRows (.of fun k => w (z, (g k).1 • z) (g k).2)).submatrix (Equiv.swap (Sum.inr i) (Sum.inr i')) id := by
    ext (a | a) b
    · simp [Equiv.swap_apply_of_ne_of_ne (Sum.inl_ne_inr (a := a) (b := i)) (Sum.inl_ne_inr (a := a) (b := i'))]
    · simp [Sum.inr_injective.swap_apply]
  rw [this, Matrix.det_permute, Equiv.Perm.sign_swap (by simpa using ne)]
  simp

theorem alt_gal_eq {ρ : MatRep F.G ιg Λ'} {S' : F.Lev} {Δ : (MC.Idx B F ιg → F.G × ιg) → Λ'} (hΔ : MC.IsGal ρ S' Δ)
    (g : MC.Idx B F ιg → F.G × ιg) (i i' : MC.Idx B F ιg) (ne : i ≠ i') (h : g i = g i') : Δ g = 0 := by
  obtain ⟨z, -, n, D, w, -, e⟩ := hΔ
  rw [e]
  refine Matrix.det_zero_of_row_eq (i := Sum.inr i) (j := Sum.inr i') (by simpa using ne) ?_
  funext b; simp [h]
end GalForm

theorem alt_glue_update {A : Type} [CommRing A] (dI : DecidableEq (MC.Idx B F Unit)) {dH : DecidableEq (Half u × Unit)} (base : MC.Conds B F Unit A)
    (c : Half u × Unit → Form u.K.fixingSubgroup Unit A) (i : Half u × Unit) (v : Form u.K.fixingSubgroup Unit A) :
    MC.Conds.glue (Function.update base u (@Function.update _ _ dH c i v)) =
      @Function.update _ _ dI (MC.Conds.glue (Function.update base u c)) ⟨u, i⟩ (v.push (B.loc F.K u.emb)) := by
  funext ⟨w, i'⟩
  by_cases hw : w = u
  · subst hw
    by_cases hi : i' = i
    · subst hi; simp [MC.Conds.glue]
    · rw [Function.update_of_ne (by simp [hi])]; simp [MC.Conds.glue, Function.update_of_ne hi]
  · rw [Function.update_of_ne (by simp [hw])]
    simp [MC.Conds.glue, Function.update_of_ne hw]

theorem alt_glue_at {A : Type} [CommRing A] (base : MC.Conds B F Unit A) (c : Half u × Unit → Form u.K.fixingSubgroup Unit A) (i : Half u × Unit) :
    MC.Conds.glue (Function.update base u c) ⟨u, i⟩ = (c i).push (B.loc F.K u.emb) := by
  simp [MC.Conds.glue]

theorem xi_alt {A : Type} [CommRing A] (x : MatRep F.G Unit R) (r : Retr 𝒯 X T) (f : Iwasawa (𝕆 R) 𝒯.G →+* A)
    (gal : ∃ Δ, MC.IsGal (B := B) (r.rep x) T Δ) :
    ∃ L : Form u.K.fixingSubgroup Unit A [⋀^(Half u × Unit)]→ₗ[A] A, ∀ c, r.xi t j x f c = L c := by
  obtain ⟨Δ₀, hΔ₀⟩ := gal
  have hg : MC.IsGal (B := B) (r.rep x) T (Classical.epsilon (MC.IsGal (B := B) (r.rep x) T)) := Classical.epsilon_spec ⟨Δ₀, hΔ₀⟩
  have unf : ∀ c, r.xi t j x f c = ArtinSoluble.C.Gal.app ((f.comp (inc R _)) ∘ Classical.epsilon (MC.IsGal (B := B) (r.rep x) T))
      (MC.Conds.glue (Function.update ((Companions₂.away t j x).map (f.comp (algebraMap _ _))) u c)) := fun c => rfl
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = (f.comp (inc R _)) ∘ Classical.epsilon (MC.IsGal (B := B) (r.rep x) T) := ⟨_, rfl⟩
  obtain ⟨base, hb⟩ : ∃ base, base = (Companions₂.away t j x).map (f.comp (algebraMap _ _)) := ⟨_, rfl⟩
  rw [← hΔ, ← hb] at unf
  have sw : ∀ g i i', i ≠ i' → Δ (g ∘ Equiv.swap i i') = -Δ g := fun g i i' ne => by
    rw [hΔ, Function.comp_apply, Function.comp_apply, alt_gal_swap hg g i i' ne, map_neg]
  have e0 : ∀ g i i', i ≠ i' → g i = g i' → Δ g = 0 := fun g i i' ne h => by
    rw [hΔ, Function.comp_apply, alt_gal_eq hg g i i' ne h, map_zero]
  refine ⟨{ toFun := fun c => r.xi t j x f c
            map_update_add' := fun c i a b => ?_
            map_update_smul' := fun c i a b => ?_
            map_eq_zero_of_eq' := fun c i i' h ne => ?_ }, fun c => rfl⟩
  · show r.xi t j x f _ = r.xi t j x f _ + r.xi t j x f _
    rw [unf, unf, unf, alt_glue_update (Classical.decEq _), alt_glue_update (Classical.decEq _), alt_glue_update (Classical.decEq _),
      show (a + b).push (B.loc F.K u.emb) = a.push (B.loc F.K u.emb) + b.push (B.loc F.K u.emb) from Finsupp.mapDomain_add]
    exact alt_app_add Δ _ _ _ _
  · show r.xi t j x f _ = a • r.xi t j x f _
    rw [unf, unf, alt_glue_update (Classical.decEq _), alt_glue_update (Classical.decEq _),
      show (a • b).push (B.loc F.K u.emb) = a • b.push (B.loc F.K u.emb) from Finsupp.mapDomain_smul _ _]
    exact (alt_app_smul Δ _ _ _ _).trans (smul_eq_mul _ _).symm
  · show r.xi t j x f c = 0
    rw [unf]
    refine alt_app_eq_zero Δ sw e0 _ (i := ⟨u, i⟩) (i' := ⟨u, i'⟩) ?_ (by simpa using ne)
    rw [alt_glue_at, alt_glue_at, h]

theorem xi_on {A : Type} [CommRing A] [IsLocalRing A] (x : MatRep F.G Unit R) (r : Retr 𝒯 X T) (hs : Small T x) {f : Iwasawa (𝕆 R) 𝒯.G →+* A}
    (k : Regular (atU f) (locTw 𝒯.π (cpt x u)) fun g => padicIntHom p _ (fixingCyclotomicCharacter g)) {c c' : Half u × Unit → Form u.K.fixingSubgroup Unit A}
    (e : ∀ i, (c' i).on (atU f) (locTw 𝒯.π (cpt x u)) = (c i).on (atU f) (locTw 𝒯.π (cpt x u))) : r.xi t j x f c' = r.xi t j x f c := by
  have key := r.xi_change (t := t) (j := j) (x := x) (f := f) (c := c) hs k (c' := c') (1 : Matrix _ _ A) fun i => by
    rw [e i, Finset.sum_eq_single i (fun b _ hb => by rw [Matrix.one_apply_ne' hb, zero_smul]) (by simp), Matrix.one_apply_eq, one_smul]
  rw [key, Matrix.det_one, one_mul]

end ArtinAllFieldsProofs.RankOneLaplace
