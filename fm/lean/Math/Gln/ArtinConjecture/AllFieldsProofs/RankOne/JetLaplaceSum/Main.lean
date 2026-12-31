import Gln.ArtinConjecture.AllFieldsProofs.RankOne.JetLaplaceSum.TaylorPoint
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.JetLaplaceHolomorphic
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
open scoped ArtinAllFields.EF.An
open ArtinAllFieldsProofs.RankOneLaplace
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}

theorem mem_hol_val {ι : 𝕆 R →+* C} (pt : IsPoint ι) {m : Emb p u.K → ℤ} {G' : Type}
    (c : Form G' Unit (Iwasawa (𝕆 R) 𝒯.G)) (z : Chars 𝒯.G C → G' → Unit → C)
    (hz : ∀ g k, HolOn (𝒯.hyp t C m) (z · g k)) :
    (fun χ' => (c.map (ev pt χ')).val (z χ')) ∈ 𝒯.hol t C m C := by
  have h : (fun χ' => (c.map (ev pt χ')).val (z χ')) =
      ∑ q ∈ c.support, (fun χ' : Chars 𝒯.G C => ev pt χ' (c q)) * (fun χ' => z χ' q.1 q.2) := by
    funext χ'
    rw [form_val_map, Finsupp.sum, Finset.sum_apply]
    rfl
  rw [h]
  exact Subalgebra.sum_mem _ fun q _ => Subalgebra.mul_mem _ (Torus.holOn_ev pt (c q)) (hz q.1 q.2)

theorem jet_xi_eq_laplaceSum_jets (x : MatRep F.G Unit R) (r : Retr 𝒯 X T) {ι : 𝕆 R →+* C} (pt : IsPoint ι) {m : Emb p u.K → ℤ} (γ : Path 𝒯 t C m)
    (fs : Fin (2 * hu u) → Form u.K.fixingSubgroup Unit (Iwasawa (𝕆 R) 𝒯.G)) {e : Chars 𝒯.G C → cmType u.K t × Unit → u.K.fixingSubgroup → Unit → C}
    (hol : ∀ a g i, HolOn (𝒯.hyp t C m) (e · a g i)) :
    γ.jet (xiU t j x r pt fs e) = lap t j x r (γ.tay pt) (fun i => (fs i).map (γ.tay pt))
      (Matrix.of fun i a => γ.jet fun χ' => ((fs i).map (ev pt χ')).val (e χ' (rig u t a, ()))) := by
  let aH : Matrix (Fin (2 * hu u)) (Half u) (𝒯.hol t C m C) := Matrix.of fun i a =>
    ⟨fun χ' => ((fs i).map (ev pt χ')).val (e χ' (rig u t a, ())), mem_hol_val pt (fs i) _ fun g k => hol _ g k⟩
  have key : xiU t j x r pt fs e = (lap t j x r (evH t pt m) (fun i => (fs i).map (evH t pt m)) aH).1 := by
    funext χ'
    change _ = atH t m χ' (lap t j x r (evH t pt m) (fun i => (fs i).map (evH t pt m)) aH)
    rw [lap_map, atHyperplane_comp_evalHyperplane]
    unfold xiU
    congr 1
    funext i
    rw [form_map_comp, atHyperplane_comp_evalHyperplane]
  rw [key]
  change (γ.jetHom C).toRingHom (lap t j x r (evH t pt m) (fun i => (fs i).map (evH t pt m)) aH) = _
  rw [lap_map, ← tay_eq]
  congr 1
  funext i
  rw [form_map_comp, ← tay_eq]

end ArtinAllFieldsProofs.JetLaplaceHolomorphic
