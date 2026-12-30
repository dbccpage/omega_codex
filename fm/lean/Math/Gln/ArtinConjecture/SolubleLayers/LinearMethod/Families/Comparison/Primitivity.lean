import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.NormRelations.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Comparison.ResidualTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Comparison.Levels
noncomputable section
namespace ArtinSoluble.L.Fam
open IsLocalRing
variable {p : ℕ} [Fact p.Prime] (D : Setting p) {A A₁ : Type} [CommRing A] [IsLocalRing A] [CommRing A₁] [IsLocalRing A₁]

structure Input [IsIso D.B] (V : Values D.B D.basic) (V₁ : Values D.B .one) : Prop where
  laws : V.Laws
  laws₁ : V₁.Laws
  per : V₁.per = V.per
  z : V₁.z = V.z
  prim : PrimOne D V₁

def Prim (V : Values D.B D.basic) (X : Forms D.B D.basic D.K A) : Prop :=
  ∀ S 𝓛, IsLevel D.K.toSubgroup S → D.pR ⊆ S → IsPrimeSet D.K.toSubgroup 𝓛 → Disjoint S 𝓛 →
    AtLarge D S 𝓛 fun T _ => ∀ b t, Through D (S \ pPlaces p) 𝓛 (V.Θ X (br D b) T t)

@[simp] theorem branchCharacter_false : br D false = 1 := rfl
theorem branchCharacter_true (g) : (br D true g : ℂ_[p]) = (D.ω g : ℤ) := rfl
theorem br_sq_eq_one (b : Bool) : br D b ^ 2 = 1 := by
  cases b
  · exact one_pow 2
  · exact ContinuousMonoidHom.ext fun g => Units.ext (by rcases Int.units_eq_one_or (D.ω g) with e | e <;> simp [branchCharacter_true, e])
theorem br_eq_one_of_mem (b : Bool) {g : D.K.toSubgroup} (h : g.1 ∈ D.Kω) : br D b g = 1 := by
  cases b; exacts [rfl, Units.ext (by simp [branchCharacter_true, (D.mem_Kω.1 h).2])]
theorem br_unramifiedOutside (b : Bool) (S : Set (Place p)) : Z.UnrOut S (br D b) := fun w _ g h => br_eq_one_of_mem D b (D.K1_le_Kω (D.K1_unram w ⟨h, D.K_le_F g.2⟩))
theorem branchCharacter_mem (b : Bool) (g) : (br D b g : ℂ_[p]) ∈ Z.WittSubring p := by cases b; exacts [one_mem _, intCast_mem _ _]
theorem isFix_branchCharacter (b : Bool) : IsFix (br D b) := ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, br_sq_eq_one D b⟩,
  ⟨0, fun w g h => by rw [br_unramifiedOutside D b ∅ w id g h, one_pow]⟩, _, isLevel_pPlaces _, br_unramifiedOutside D b _⟩

variable {D} [IsNoetherianRing A] [PComplete p A] [IsNoetherianRing A₁] [PComplete p A₁]
  {S Z 𝓛 : Set (Place p)} [Fact (IsLevel D.K.toSubgroup S)] {Θ F : (edge D.B D.K S).𝔸 A}

theorem Through.primitive (h : Through D Z 𝓛 Θ) : Θ.Primitive := let ⟨_, a, b, c, _⟩ := h; fun m => c (a.radical_le_iff.2 b m)
theorem Through.congr (h : Through D Z 𝓛 Θ) (e : F - Θ ∈ (edge D.B D.K S).𝕀 A) : Through D Z 𝓛 F := 
  h.imp fun 𝔫 ⟨a, b, c, d⟩ => ⟨a, b, fun m => c ((𝔫.sub_mem_iff_right m).1 (b e)), d⟩
theorem Through.of_dvd_pow (h : Through D Z 𝓛 Θ) {n : ℕ} (e : F ∣ Θ ^ n) : Through D Z 𝓛 F := 
  h.imp fun 𝔫 ⟨a, b, c, d⟩ => ⟨a, b, fun m => c (a.mem_of_pow_mem n (𝔫.mem_of_dvd e m)), d⟩
theorem through_iff : Through D Z 𝓛 Θ ↔ Θ ∉ ResidualTwists.ideal _ (toCl D.K.toSubgroup S '' {g | ∃ w, w ∈ 𝓛 ∧ g.1 ∈ w.D ∨ w ∈ Z ∧ g.1 ∈ w.I}) A := by
  simp only [ResidualTwists.notMem, Set.forall_mem_image]
  exact exists_congr fun _ => .and .rfl (.and .rfl (.and .rfl ⟨fun h g ⟨w, k⟩ => h w g k, fun h w g k => h ⟨w, k⟩⟩))
theorem Through.mul (h : Through D Z 𝓛 Θ) (k : Through D Z 𝓛 F) : Through D Z 𝓛 (Θ * F) :=
  through_iff.2 fun m => (ResidualTwists.mem_or m).elim (through_iff.1 h) (through_iff.1 k)
theorem through_spec (j : A →+* A₁) [IsLocalHom j] : Through D Z 𝓛 ((edge D.B D.K S).spec j Θ) ↔ Through D Z 𝓛 Θ := by
  rw [through_iff, through_iff, ResidualTwists.spec_mem]

end ArtinSoluble.L.Fam
