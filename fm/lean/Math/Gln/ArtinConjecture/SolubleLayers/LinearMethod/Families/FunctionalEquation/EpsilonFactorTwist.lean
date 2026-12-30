import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.FunctionalEquation.EpsilonFactors
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicCharacters

noncomputable section
namespace ArtinSoluble.L.Fam.FamilyFunctionalEquation
open Filter Topology
open Z (Form IsFieldSeq IsSetSeq IsPadicAvatar₂ los los_eventually_forall)
open ArtinGalois.Z (epsF)
open C.Zeta (pl grp)
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {t : Bool} {k l : GQ → ℤ}
  {K : IntermediateField ℚ Qb} [NumberField K] {π : Form} {v : QPlace} {χ ξ ν : GQ → ℂ_[p]} {M : ℕ} {η α : AutomorphicRepresentationsGL.Hecke K}
open WeilDeligneTheory.F (CompletionUnits od)
open C.Zeta.FunctionalEquation₂ (lo)

theorem K_eq (h : π.G = grp K) : π.K = K := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup K, ← InfiniteGalois.fixedField_fixingSubgroup π.K]; exact congrArg _ h

theorem exists_hecke (h : HasWt B (grp K) χ k) : ∃ (η : AutomorphicRepresentationsGL.Hecke K) (a : _), LocalCoefficients.Alg η (-a) ∧ IsPadicAvatar₂ B.ι η χ := by
  obtain ⟨π, e, a, -⟩ := h
  obtain rfl := K_eq e
  obtain ⟨η, k, h, a⟩ := a.exists_hecke
  exact ⟨η, k, h.alg, a⟩

theorem lo_mul (w) : lo (η.mul α) w = lo η w * lo α w := C.Zeta.FunctionalEquation₂.lo_mul ..

theorem recip_mem (w : (Z.PadicHeckeCharacter.pt K v).W) : Z.PadicHeckeCharacter.recip K v w ∈ CompletionUnits (pl K v) ↔ w.1 ∈ v.I := by
  rw [WeilDeligneTheory.F.mem_completionUnits_iff_valued, le_antisymm_iff, ← Valued.toNormedField.norm_le_one_iff, ← Valued.toNormedField.one_le_norm_iff, ← le_antisymm_iff]
  change ‖(Z.PadicHeckeCharacter.recip K v w).val‖ = 1 ↔ _
  rw [Z.PadicHeckeCharacter.norm_recip, zpow_eq_one_iff_right₀ (Nat.cast_nonneg _) (by exact_mod_cast (Z.Form.FC.one_lt_q _).ne')]
  exact (WeilDeligneTheory.weil.ker _ _ w.2).1.trans (and_iff_left (Z.PadicHeckeCharacter.mem_grp w))

theorem recip_eq (h : HasWt B (grp K) ξ 0) (a : IsPadicAvatar₂ B.ι α ξ) (w : (Z.PadicHeckeCharacter.pt K v).W) : ξ w = B.ι (lo α (pl K v) (Z.PadicHeckeCharacter.recip K v w)) := by
  obtain ⟨m, e⟩ := C.Zeta.FunctionalEquation₂.avatar_eq_loc_mul (B := B.toZ) (F := K) (v := v) (k := 0)
  have := e 1 _ (by simpa using C.IsAlg.zpow (B := B.toZ) h 0) .one w
  have o (w u) : (AutomorphicRepresentationsGL.Hecke.one K).loc w u = 1 := by simp [AutomorphicRepresentationsGL.Hecke.loc_apply, AutomorphicRepresentationsGL.Hecke.one]
  rw [o, Pi.one_apply, Units.val_one, B.ι.map_one, one_mul] at this
  rw [e ξ α h a w, ← this, mul_one]; rfl

theorem pow_iff (h : HasWt B (grp K) ξ 0) (a : IsPadicAvatar₂ B.ι α ξ) (v) (M : ℕ) :
    (∀ u ∈ CompletionUnits (pl K v), lo α (pl K v) u ^ M = 1) ↔ ∀ i ∈ grp K, i ∈ v.I → ξ i ^ M = 1 := by
  have e (w) : lo α (pl K v) (Z.PadicHeckeCharacter.recip K v w) ^ M = 1 ↔ ξ w ^ M = 1 := by
    rw [recip_eq h a, ← B.ι.map_pow, map_eq_one_iff _ B.ι.injective, ← Units.val_pow_eq_pow_val, Units.val_eq_one]
  exact ⟨fun u i m I => (e ⟨i, (WeilDeligneTheory.weil.le (Z.PadicHeckeCharacter.pt K v)).1 ⟨I, m⟩⟩).1 (u _ ((recip_mem _).2 I)),
    fun u => Z.PadicHeckeCharacter.recip_surj.forall.2 fun w n => (e w).2 (u _ (Z.PadicHeckeCharacter.mem_grp w) ((recip_mem w).1 n))⟩

section
open Z.Form Z.Form.FC
variable {w : RamanujanSelberg.Pl π.K} {μ : Fin π.f.n → (WeilDeligneTheory.ptV π.K w).Kˣ →* ℂˣ} {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε r)
  {V : LocalCorrespondence.WD (LocalCorrespondence.lf w) π.f.n} (hV : π.IsPar w V) (h : Sum (x := WeilDeligneTheory.ptV π.K w) a V π.x μ)
include L hV h

theorem epsF_eq_prod_ep : epsF π w 0 = ∏ i, ep (μ i) := by
  have key {p : (ℂ → ℂ) → Prop} {z} (e : ∃ γ, p γ) (u : ∀ γ, p γ → γ 0 = z) : Classical.epsilon p 0 = z := u _ (Classical.epsilon_spec e)
  obtain ⟨Φ, f⟩ := exists_frob (LocalCorrespondence.lf w)
  refine key ⟨_, a, ε, r, V, Φ, _, L, hV, f, (C.Zeta.TateFactors.isStdPsi_iff (x := WeilDeligneTheory.ptV π.K w)).2 rfl, fun _ => rfl⟩ ?_
  rintro γ ⟨a', ε, r, U, Φ, ψ, L', hU, f, s, e⟩
  obtain rfl := (C.Zeta.TateFactors.isStdPsi_iff (x := WeilDeligneTheory.ptV π.K w)).1 s
  obtain rfl := llc.2.2.2.1 _ _ L.1 L'.1
  rw [e, zero_add]
  exact (h.iso (hV.unique hU)).eps L' π.odd.pos f

set_option maxHeartbeats 1000000 in
omit hV h in
theorem par_tw {P} (hP : π.IsCusp P) (η : AutomorphicRepresentationsGL.Hecke π.K) (u x wts h) (w) : ∃ (V U : LocalCorrespondence.WD (LocalCorrespondence.lf w) π.f.n) (X : GL (Fin π.f.n) ℂ),
    π.IsPar w V ∧ (ofCusp (P.tw η) u π.odd x wts h).IsPar w U ∧ U.N * X.1 = X.1 * V.N ∧
      ∀ g, U.ρ g * X.1 = (η.loc w (a (LocalCorrespondence.lf w) g) : ℂ) • (X.1 * V.ρ g) := by
  obtain ⟨σ, ⟨e, he⟩, hσ⟩ := hP.par L w
  obtain ⟨τ, i, hτ⟩ := (isCusp_ofCusp (P.tw η) u π.odd x wts h).par L w
  obtain ⟨f, hf⟩ := RegularReciprocity.WeilDeligneComparison₂.repIso_trans ((LocalCoefficients.locF_holds _ _ _ w).2.2.1 _ ((LocalCoefficients.locF_holds _ _ P _).2.2.2.1 η)) (RegularReciprocity.WeilDeligneComparison₂.repIso_symm i)
  obtain ⟨X, hN, hX⟩ := L.2.2.tw _ _ σ τ (η.loc _) (AutomorphicRepresentationsGL.Hecke.loc_cont _ _) ⟨e.trans f, fun g b =>
    (hf g (e b)).symm.trans ((f.map_smul _ _).trans (congrArg (_ • f ·) (he g b).symm))⟩
  exact ⟨_, _, X, (hσ _).2 (iso_refl _), (hτ _).2 (iso_refl _), hN, hX⟩

end

variable (B K v χ M) in
def Flat : Prop := ∃ η : AutomorphicRepresentationsGL.Hecke K, IsPadicAvatar₂ B.ι η χ ∧ ∀ u ∈ CompletionUnits (pl K v), lo η (pl K v) u ^ M = 1

theorem Flat.eq (hχ : HasWt B (grp K) χ k) (hξ : HasWt B (grp K) ξ 0) (hν : HasWt B (grp K) ν 0) :
    Flat B K v (ξ * χ) M → Flat B K v (ν * χ) M → ∀ i ∈ grp K, i ∈ v.I → ξ i ^ M = ν i ^ M := by
  obtain ⟨η, _, -, a⟩ := exists_hecke hχ
  obtain ⟨α, _, -, b⟩ := exists_hecke hξ
  obtain ⟨β, _, -, c⟩ := exists_hecke hν
  rintro ⟨_, x, h⟩ ⟨_, y, k⟩ i m I
  obtain rfl := (b.mul a).unique x
  obtain rfl := (c.mul a).unique y
  lift i to (Z.PadicHeckeCharacter.pt K v).W using (WeilDeligneTheory.weil.le (Z.PadicHeckeCharacter.pt K v)).1 ⟨I, m⟩
  have key (a b c : ℂˣ) (e : (a * c) ^ M = (b * c) ^ M) : B.ι a ^ M = B.ι b ^ M := by
    rw [mul_pow, mul_pow, mul_left_inj] at e
    simpa using congrArg (B.ι ·.1) e
  rw [lo_mul] at h k
  rw [recip_eq hξ b, recip_eq hν c]
  exact key _ _ _ ((h _ ((recip_mem i).2 I)).trans (k _ ((recip_mem i).2 I)).symm)

def big (p d M : ℕ) : ℕ := M * ((M ^ 2 * p) ^ d).factorial

variable (B K π v χ ξ) in
def Stable : Prop := ∃ M ≠ 0, ToralAt π v M ∧ (∀ g ∈ grp K, ξ g ^ M = 1) ∧
  (v.char = p → ¬ Flat B K v χ (big p (grp K).index M)) ∧ (v.char ≠ p → π.Unr v ∧ ∀ i ∈ grp K, i ∈ v.I → ξ i = 1)

def lft (w : RamanujanSelberg.Pl K) : QPlace := (C.Zeta.place_surjective_of_field K w).choose

theorem place_liftedPlace (w : RamanujanSelberg.Pl K) : pl K (lft w) = w := (C.Zeta.place_surjective_of_field K w).choose_spec

open Classical in
variable (B K π) in
def HasRoot (T : Set QPlace) (r : ℂ_[p]) : Prop :=
  ∀ᶠ s : Finset (RamanujanSelberg.Pl K) in atTop, (∏ w ∈ s, if lft w ∈ T then 1 else B.ι (epsF π (π.pl (lft w)) 0)) = r

end ArtinSoluble.L.Fam.FamilyFunctionalEquation
