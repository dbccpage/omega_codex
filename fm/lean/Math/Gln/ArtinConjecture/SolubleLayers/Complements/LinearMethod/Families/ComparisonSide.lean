import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Comparison.Sides
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Scalars
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fam.FamilyComparison
open IsLocalRing Filter Ultra Topology

variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {V : Values B W} {L L₁ : LimitField p}
  [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] {S T : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] {A A₁ : Type}
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [IsAdicComplete (maximalIdeal A) A]
  [CommRing A₁] [IsLocalRing A₁] [IsNoetherianRing A₁] [PComplete p A₁] [IsAdicComplete (maximalIdeal A₁) A₁] {ν : Ch L}
  {X : Forms B W L A} {X₁ : Forms B W L₁ A₁} (j : A₁ →+* A) [IsLocalHom j]


variable {x : A →+* Ultra ℂ_[p]} {P Q : Bool → (edge B L S).𝔸 A}

theorem side (hV : V.IsNormalisedByLocalModel) (h : V.IsΘ X ν S P) (hx : x ∈ X.pts) :
    Side V S x P (fun t n χ => algebraMap _ _ (V.scal t (cen B L (X.π x)) n.factorial (ν * χ))) fun per χ => HasL B (X.π x) per S (ν * χ) := by
  obtain ⟨_, -, l⟩ := X.lim _ hx
  constructor <;> simp only [tw_eq]
  · exact hV.isSharp l h.fix (h.out _ hx)
  intro t δ η cr f d
  replace cr := crit_θ (tw_eq ν δ ▸ crit_fin cr h.fix.fin) V.z
  obtain ⟨m, m0, hm⟩ := f.exists_pow_eq_one
  filter_upwards [factorial_tendsto_atTop.eventually (((h.out _ hx t).val.at (δ * η)).and ((hV.scal_ne_zero t l.isFix_cen h.fix).at δ)),
    eventually_ge_atTop (2 * m)] with n ⟨a, b⟩ le
  rintro _ rfl
  obtain ⟨k, e⟩ := Nat.dvd_factorial (by omega) le
  have ev : Even n.factorial := by simp [e]
  simp only [← mul_assoc] at a
  have := a ev V.z (crit_mul (cr _) f)
  rw [tw_mul _ η, hV.scal_mul _ _ _ _ d, show W.N * (n.factorial / 2) = m * (k * W.N) by rw [e, mul_assoc, Nat.mul_div_cancel_left _ two_pos]; ring,
    pow_mul, ← Finset.prod_pow, Finset.prod_eq_one, one_pow, mul_one, ← tw_mul, Algebra.smul_def] at this
  · exact ⟨(map_ne_zero _).2 (b ev _ (cr _)), this⟩
  · intro v _
    obtain ⟨g, e⟩ : ∃ g, B.comp v.emb (tw 1 η) (Values.pUnit _) = tw 1 η g := ⟨_, B.comp_apply ..⟩
    rw [e]; simpa [tw] using congrArg Units.val (DFunLike.congr_fun hm (toCl _ S g))

end ArtinSoluble.L.Fam.FamilyComparison
