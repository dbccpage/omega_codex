import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.ComplexPair
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.UniversalTwists

namespace ArtinSoluble.R.Setting
variable {p : ℕ} [Fact p.Prime] (D : Setting p)

@[ext] structure Adm (n : ℕ) where
  L : D.Layer
  adm : L.Admissible n

noncomputable instance (n : ℕ) : SemilatticeSup (D.Adm n) where
  le a b := b.L ≤ a.L
  le_refl _ := le_rfl
  le_trans _ _ _ h h' := h'.trans h
  le_antisymm _ _ h h' := Adm.ext (le_antisymm h' h)
  sup a b := ⟨a.L ⊓ b.L, a.adm.inf b.adm⟩
  le_sup_left _ _ := inf_le_left
  le_sup_right _ _ := inf_le_right
  sup_le _ _ _ := le_inf

theorem Adm.le_def {D : Setting p} {n : ℕ} {a b : D.Adm n} : a ≤ b ↔ b.L ≤ a.L := .rfl

def basisVectorStabilizer : Subgroup D.GK where
  carrier := {g | D.rot g = 0}
  one_mem' := D.rot_one
  mul_mem' {a b} (ha : _ = _) (hb : _ = _) := by simp [D.rot_mul _ (D.K_le_F a.2) _ (D.K_le_F b.2), ha, hb]
  inv_mem' {a} (ha : _ = _) := by simpa [ha] using (D.rot_mul _ (D.K_le_F a⁻¹.2) _ (D.K_le_F a.2)).symm

variable {D} in
def Layer.IsLam (B : D.Layer) (lam : ℤ_[p]ˣ) (g g' : D.GK) : Prop :=
  ∃ k : ℕ, ∀ l : ℕ, Odd l → (p : ℤ_[p]) ^ k ∣ lam - l → B.toGal g' = B.toGal g ^ l

class Strict (D : Setting p) where
  set : Bool → Set (Place p)
  isPrimeSet (D) : ∀ t, IsPrimeSet D.K.toSubgroup (set t)
  subset (D) : ∀ t, set t ⊆ pPlaces p
  nonempty (D) : ∀ t, (set t).Nonempty

abbrev strictAt [s : D.Strict] := s.set

@[reducible] instance (priority := low) Strict.half : D.Strict where
  set t := (D.side t).ConjugatePlaces
  isPrimeSet t := (D.side t).isPrimeSet_conjugatePlaces (by cases t <;> exact D.K_le_E)
  subset t := (D.side t).Pbar_subset_pPlaces
  nonempty t := (D.side t).nonempty_Pbar

@[reducible] noncomputable def frame [D.Strict] (n : ℕ) (lam : ℤ_[p]ˣ) : Frame D.GK where
  ι := D.Adm n
  grp L := L.L.sub
  Bot B L := L.L.HasBottom n B.L
  M := D.basisVectorStabilizer
  Lam B := B.L.IsLam lam
  tame := {g | ∃ w ∉ pPlaces p, (g : 𝔾 p) ∈ w.I}
  Pl := Place p
  strict := D.strictAt

variable {D} (B : D.Layer) (lam : ℤ_[p]ˣ) {g : D.GK}

@[simp] theorem mem_basisVectorStabilizer : g ∈ D.basisVectorStabilizer ↔ D.rot g = 0 := .rfl

theorem Layer.mem_sub_inf_basisVectorStabilizer : g ∈ B.sub ⊓ D.basisVectorStabilizer ↔ (g : 𝔾 p) ∈ B.U ∧ (g : 𝔾 p) ∈ D.K1 :=
  ⟨fun h => ⟨h.1, D.mem_K1.2 ⟨B.le_Kω h.1, h.2⟩⟩, fun h => ⟨h.1, (D.mem_K1.1 h.2).2⟩⟩

theorem Layer.exists_pow_toGal_eq_one : ∃ k, ∀ g : D.GK, (g : 𝔾 p) ∈ D.Kω → B.toGal g ^ p ^ k = 1 := by
  obtain ⟨k, hk⟩ := (Layer.isPGroup_ker (le_top : B ≤ ⊤)).exists_card_eq
  refine ⟨k, fun g hg => ?_⟩
  have := pow_card_eq_one' (x := (⟨B.toGal g, by simpa using hg⟩ : (Layer.res (le_top : B ≤ ⊤)).ker))
  rw [hk] at this
  exact congrArg Subtype.val this

theorem Layer.exists_isLam : ∃ k : ℕ, ∀ l : ℕ, (p : ℤ_[p]) ^ k ∣ lam - l → ∀ g g' : D.GK, (g : 𝔾 p) ∈ D.Kω ∨ Odd l →
    B.toGal g' = B.toGal g ^ l → B.IsLam lam g g' := by
  obtain ⟨k, hk⟩ := B.exists_pow_toGal_eq_one
  refine ⟨k, fun l hl g g' hg h => ⟨k, fun m hm hm' => h.trans ?_⟩⟩
  have e : l ≡ m [MOD p ^ k] := Nat.modEq_iff_dvd.2 <| by
    simpa using (PadicInt.pow_p_dvd_int_iff (p := p) k (m - l)).1 (by simpa using dvd_sub hl hm')
  rcases hg with hg | hg
  · exact pow_eq_pow_of_modEq e (hk g hg)
  · refine pow_eq_pow_of_modEq ((Nat.modEq_and_modEq_iff_modEq_mul (m := 2) ?_).1 ⟨?_, e⟩) ?_
    · exact Nat.coprime_two_left.2 D.p_odd.pow
    · exact (Nat.odd_iff.1 hg).trans (Nat.odd_iff.1 hm).symm
    · rw [pow_mul, ← map_pow]
      exact hk _ (D.mem_Kω.2 ⟨(g ^ 2).2, by simp⟩)

theorem Layer.isLam_one (g : D.GK) : B.IsLam 1 g g :=
  (B.exists_isLam 1).elim fun _ h => h 1 (by simp) g g (.inr odd_one) (by simp)

theorem Layer.isLam_σ : B.IsLam lam D.σK D.σK := by
  have : B.toGal D.σK ^ 2 = 1 := by rw [sq, ← map_mul, Layer.toGal_eq_one]; exact B.N_le D.σ_sq
  exact ⟨0, by rintro _ ⟨m, rfl⟩ -; rw [pow_succ, pow_mul, this]; simp⟩

end ArtinSoluble.R.Setting
