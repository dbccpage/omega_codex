import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.Existence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Approximation
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fam
open IsLocalRing Filter Ultra Topology
open Z (Form IsFieldSeq IsSetSeq)
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {V : Values B W} {L L₁ : LimitField p}
  [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] {S T : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] {A A₁ : Type}
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [IsAdicComplete (maximalIdeal A) A]
  [CommRing A₁] [IsLocalRing A₁] [IsNoetherianRing A₁] [PComplete p A₁] [IsAdicComplete (maximalIdeal A₁) A₁] {ν : Ch L}

theorem Values.Laws.hasΘ_lim (h : V.Laws) {π S₀ C} (hπ : IsLim B W L π S₀ C) (hν : IsFix ν) (hC : ∀ g, (ν g : ℂ_[p]) ∈ C.Br) :
    V.HasΘ hπ.forms ν S := by
  obtain ⟨bnd, op⟩ := h.op
  obtain ⟨st, ap, big⟩ := exists_approx B W S hν hπ.level bnd
  have lim (a : ℕ → ℂ_[p]) (m : ∀ᶠ m in NatHyperfilter, a m ∈ C.Br) : ∃ b, ∀ x ∈ hπ.forms.pts, HasLim a (x b) := by
    obtain ⟨l, -, hl⟩ := OverconvergentLimits.exists_lim C
    obtain ⟨b, e⟩ := (m.mono fun m h => (⟨⟨_, h⟩, rfl⟩ : ∃ b : C.Br, b.1 = a m)).choice
    exact ⟨l b, fun x (k : x = _) => k ▸ (hl b).congr e⟩
  obtain ⟨Q, h0, aux⟩ := Approx.exists_aux (X := hπ.forms) ap (fun v h i => lim _ ((hπ.rat v h).mono fun _ h => Coef.Oc_le_Br (h i)))
    fun _ _ => lim _ (.of_forall fun _ => mul_mem (natCast_mem _ _) (hC _))
  have (s : Bool) : ∃ Θ, V.IsTheta (Pt.mk C (.id _)).x π ν S s Θ := by
    obtain ⟨Θs, F, P, l, far, k⟩ := ap.one big (op L s ν S hν).1 hπ hC
    obtain ⟨Θ, e⟩ := (isUnit_eul (E := edge B L S) h0).dvd (a := F)
    rw [← Edge.spec_id _ F, e] at l
    exact ⟨Θ, ap.isTheta h.isU hν ⟨C, .id _⟩ hπ h0 (aux _ (RingHom.comp_id _)) l far (k.mono fun _ h => h.2)⟩
  choose Θ k using this
  exact Values.IsΘ.hasΘ (Θ := Θ) ⟨hν, fun x (e : x = _) => e ▸ k⟩

theorem Values.Laws.hasΘ (h : V.Laws) {X : Z.Family B.toZ L A} (hX : HasLims B W X) (hI : Interpolates W.weights X) (hS : X.S₀ ⊆ S)
    (hν : IsFix ν) (hW : ∀ g, (ν g : ℂ_[p]) ∈ Z.WittSubring p) (u : Z.UnrOut S ν) : V.HasΘ hX.forms ν S := by
  obtain ⟨bnd, op⟩ := h.op
  obtain ⟨st, ap, big⟩ := exists_approx B W S hν X.level bnd
  obtain ⟨Q, h0, aux⟩ := Approx.exists_aux (X := hX.forms) ap (fun v h i => ⟨_, fun x m => X.euler x m.1 v h i⟩)
    fun n g => (X.consts fun m => ⟨_, mul_mem (natCast_mem _ (n m)) (hW (g m))⟩).imp fun _ h x m => h x m.1
  let I := {y : Pt p A // y.x ∈ X.pts ∧ IsLim B W L (X.π y.x) X.S₀ y.C}
  have (s : Bool) : ∃ Θ, ∀ x ∈ hX.forms.pts, V.IsTheta x (X.π x) ν S s Θ := by
    choose Θs F P l far k using fun y : I => ap.one big (op L s ν S hν).1 y.2.2 fun g => Coef.Wr_le_unramifiedCompositumRing (hW g)
    have ⟨F', e⟩ : ∃ F', ∀ y : I, Edge.spec _ y.1.f F' = F y := by
      refine glue Subtype.val (fun a z => hX a ?_) (fun y => y.1.residue_surj fun c => (X.consts c).imp fun _ h => h _ y.2.1) Θs F l fun κ => ?_
      · rintro _ ⟨m, y, rfl, k⟩
        exact z ⟨y, m, k⟩
      obtain ⟨f, hf⟩ := ((big.and (ap.rich.and (ap.small κ.U))).mono fun m k => (op L s ν S hν).2.spectral hW u k.1 k.2.1 κ k.2.2).choice
      refine (hI S _ _ f Fact.out hS ap.field ap.level (hf.mono fun _ h => h.1)).imp fun a h y => (h _ y.2.1).congr ?_
      filter_upwards [hf, k y] with m hf k using hf.2 _ _ _ k.1 ((far y).mono fun n δ _ => k.2 n δ)
    obtain ⟨Θ, rfl⟩ := (isUnit_eul (E := edge B L S) h0).dvd (a := F')
    refine ⟨Θ, fun x m => ?_⟩
    obtain ⟨m', y, rfl, hπ⟩ := id m
    have l := l ⟨y, m', hπ⟩
    rw [← e] at l
    exact ap.isTheta h.isU hν y hπ h0 (aux _ m) l (far ⟨y, m', hπ⟩) ((k ⟨y, m', hπ⟩).mono fun _ h => h.2)
  choose Θ k using this
  exact Values.IsΘ.hasΘ (Θ := Θ) ⟨hν, fun x m t => k t x m⟩

end ArtinSoluble.L.Fam
