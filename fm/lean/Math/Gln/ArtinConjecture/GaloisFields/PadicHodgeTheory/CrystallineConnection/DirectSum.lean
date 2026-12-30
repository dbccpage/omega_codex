import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineConnection.LinkedLattices
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineConnection.SumConnection
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineConnection.SumHodgeTateWeights
set_option autoImplicit false
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting LocalLiftingRing
noncomputable section
namespace ArtinGaloisProofs.B3approx
variable {p : ℕ} [Fact p.Prime] {n m : ℕ}

theorem pullL_sm (j : Qb →+* Ql p) (r : Rep n (Ol p)) (w : Rep m (Ol p)) :
    PadicHodge.localPullbackRep j (sm r w) = smL (PadicHodge.localPullbackRep j r) (PadicHodge.localPullbackRep j w) := funext fun γ => by
  simp only [PadicHodge.localPullbackRep, generic_blockSum]; rfl

theorem crystalline_sm {k : Fld} {P : Ideal Zb} {r : Rep n (Ol p)} {w : Rep m (Ol p)}
    (hr : PadicHodge.D.cris n p k P r) (hw : PadicHodge.D.cris m p k P w) : PadicHodge.D.cris (n + m) p k P (sm r w) :=
  ⟨⟨hr.1.1, hr.1.2.1, hr.1.2.2.1, isRep_blockSum hr.1.2.2.2 hw.1.2.2.2⟩, fun j hj => by
    rw [pullL_sm]; exact ⟨isRepL_smL (hr.2 j hj).1 (hw.2 j hj).1, admissible_smL (hr.2 j hj).2 (hw.2 j hj).2⟩⟩

theorem deRham_sm {k : Fld} {P : Ideal Zb} {r : Rep n (Ol p)} {w : Rep m (Ol p)} {h h' : HodgeTateWeightFamily p}
    (hr : PadicHodge.D.dR n p k P r h) (hw : PadicHodge.D.dR m p k P w h') :
    PadicHodge.D.dR (n + m) p k P (sm r w) fun j => h j + h' j :=
  ⟨⟨hr.1.1, hr.1.2.1, hr.1.2.2.1, isRep_blockSum hr.1.2.2.2 hw.1.2.2.2⟩, fun j hj => by
    rw [pullL_sm]
    have d : PadicHodge.DeR (PadicHodge.localGaloisComap j k P) (smL (PadicHodge.localPullbackRep j r) (PadicHodge.localPullbackRep j w)) :=
      ⟨isRepL_smL (hr.2 j hj).1.1 (hw.2 j hj).1.1, admissible_smL (hr.2 j hj).1.2 (hw.2 j hj).1.2⟩
    exact ⟨d, hasHT_smL_add ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ d) ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ (hr.2 j hj).1)
      ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ (hw.2 j hj).1) (hr.2 j hj).2 (hw.2 j hj).2⟩⟩

theorem related_blockSum {k : Fld} {P : Ideal Zb} (t : ArtinGalois.Loc.IsPadicPlace p k P) {ρ ρ' : Rep n (Ol p)}
    {σ σ' : Rep m (Ol p)} (s₁ : simB PadicHodge.D n p k P ρ ρ') (s₂ : simB PadicHodge.D m p k P σ σ') :
    simB PadicHodge.D (n + m) p k P (sm ρ σ) (sm ρ' σ') := by
  obtain ⟨fd, hP, X, -, h2⟩ := (padicHodge_properties.si n p k P _ _).1 s₁
  obtain ⟨h₁, k₁, le₁, f₁, c₁⟩ := h2 t.2.2
  obtain ⟨-, -, Y, -, h4⟩ := (padicHodge_properties.si m p k P _ _).1 s₂
  obtain ⟨h₂, k₂, le₂, f₂, c₂⟩ := h4 t.2.2
  have f₃ := fd_sup f₁ f₂
  refine (padicHodge_properties.si (n + m) p k P _ _).2 ⟨fd, hP, bd X Y, fun z => (z t.2.2).elim, fun _ =>
    ⟨fun j => h₁ j + h₂ j, k₁ ⊔ k₂, le₁.trans le_sup_left, f₃, ?_⟩⟩
  rw [← sm_cj_cj_eq_cj_bd]
  exact connects_blockSum padicHodge_properties.a (good t) c₁ c₂ fun u v ru rv su sv => ⟨deRham_sm su.1 sv.1,
    crystalline_sm (cris_res ⟨f₁, t.2⟩ f₃ (loc_mono le_sup_left) (ru.mono (loc_mono le₁)) su.2)
      (cris_res ⟨f₂, t.2⟩ f₃ (loc_mono le_sup_right) (rv.mono (loc_mono le₂)) sv.2)⟩

theorem lattice_sm {k : Fld} {P : Ideal Zb} {U : Rep n (Ql p)} {V : Rep m (Ql p)} {W : Rep (n + m) (Ql p)}
    {ρ : Rep n (Ol p)} {σ : Rep m (Ol p)} (l : ArtinGalois.Loc.Lat k P U ρ) (l' : ArtinGalois.Loc.Lat k P V σ)
    (s : ArtinGalois.Loc.IsSum (loc k P) U V W) : ArtinGalois.Loc.Lat k P W (sm ρ σ) := by
  obtain ⟨X, e⟩ := l
  obtain ⟨Y, e'⟩ := l'
  refine ⟨bd X Y, fun g hg => ?_⟩
  have hW : W g = bd (U g) (V g) := Units.ext (s g hg)
  rw [hW, generic_blockSum, ← bd_inv, ← bd_mul, ← bd_mul]
  exact congrArg₂ bd (e g hg) (e' g hg)

open ArtinGalois.Loc in
theorem approx_sum {k : Fld} {P : Ideal Zb} (t : ArtinGalois.Loc.IsPadicPlace p k P) {U U' : Rep n (Ql p)}
    {V V' : Rep m (Ql p)} {W W' : Rep (n + m) (Ql p)} (a : Approx k P U U') (b : Approx k P V V')
    (s : IsSum (loc k P) U V W) (s' : IsSum (loc k P) U' V' W') : Approx k P W W' := by
  obtain ⟨k₁, le₁, f₁, ρ, ρ', l₁, l₂, s₁, -, -⟩ := exists_simB_of_approx t a
  obtain ⟨k₂, le₂, f₂, σ, σ', m₁, m₂, s₂, -, -⟩ := exists_simB_of_approx t b
  have f₃ := fd_sup f₁ f₂
  have e₁ : loc (k₁ ⊔ k₂) P ≤ loc k₁ P := loc_mono le_sup_left
  have e₂ : loc (k₁ ⊔ k₂) P ≤ loc k₂ P := loc_mono le_sup_right
  have e₃ : loc (k₁ ⊔ k₂) P ≤ loc k P := e₁.trans (loc_mono le₁)
  exact approx_of_simB t (le₁.trans le_sup_left) f₃
    (lattice_sm (l₁.mono e₁) (m₁.mono e₂) fun g hg => s g (e₃ hg))
    (lattice_sm (l₂.mono e₁) (m₂.mono e₂) fun g hg => s' g (e₃ hg))
    (related_blockSum ⟨f₃, t.2⟩ (simB_restrict f₃ e₁ s₁) (simB_restrict f₃ e₂ s₂))

end ArtinGaloisProofs.B3approx
