import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.Defs
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.FrobeniusReciprocity
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.CentralCharacter
import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.SupercuspidalTempered
noncomputable section
open MeasureTheory Filter Matrix NumberField Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ opR trR)
open scoped SimpleTraceFormula SimpleTraceFormula.SpectralComparison
namespace ArtinSoluble.X.CyclicBaseChange₂
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction LocalLanglandsCorrespondence
open AutomorphicTensorProduct hiding Pl
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
variable {k k' : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField k] [NumberField k'] {d n : ℕ} {s σ η} (C : AutomorphicRepresentationsGL.CycExt k k' d s σ η) {v : Pl k} {w : Pl k'}
  {P : Ideal Zb} (hP : P.IsMaximal) {A B : Isob k} {A' B' : Isob k'} {θ φ : G → ℂ}
local notation "𝐱" => PolarisedDeformation.pt k P hP
local notation "𝐲" => PolarisedDeformation.pt k' P hP
local notation "𝐫" => restrictConjCharacter (Pt.W (PolarisedDeformation.pt k' P hP)) 1

theorem BaseChangeParameter₂.step (hd : d.Prime) (o : ov C.le (𝐱).v = {(𝐲).v}) : BaseChangeParameter₂.Step 𝐱 𝐲 (lch η (𝐱).v) d := by
  obtain ⟨-, sp, ns, -, pw, -⟩ := AutomorphicTensorProduct.places k k' d s σ η C hd (𝐱).v
  replace pw : ∀ a, (η.loc (𝐱).v a : ℂ) ^ d = 1 := fun a => congrArg Units.val (DFunLike.congr_fun pw a)
  have l : (𝐱).IsLocalExtension 𝐲 := ⟨C.le, rfl⟩
  have := Fact.mk hd
  refine ⟨l, BaseChangeAndInduction.continuous_heckeChar_localChar η _, hd.pos, pw, ?_, fun w => ?_⟩
  · obtain ⟨a, ne⟩ := DFunLike.ne_iff.1 (mt sp.2 (ns.2 ⟨_, o⟩))
    obtain ⟨w, rfl⟩ := ga.rc.surj 𝐱 a
    exact ⟨w, orderOf_eq_prime (pw _) (mt Units.val_eq_one.1 ne)⟩
  obtain ⟨χ, hc, hχ, ar⟩ := SimpleTraceFormula.LocalDegreesAndTwists.chi_ex C
  exact ((bct.eta_val hc ar hP w).congr_left.trans (hχ _)).trans ⟨fun h => (WeilDeligneTheory.E.memW l).2 ⟨w.2, ((weil.le 𝐱).2 w.2).1, h⟩, fun h => ga.W_le_gal 𝐲 h⟩

theorem res_split (hd : d.Prime) (tc : IsTotallyComplex k) (o : ov C.le (𝐱).v ≠ {(𝐲).v}) (u : AutomorphicTensorProduct.Unit A) (u' : AutomorphicTensorProduct.Unit A') (h : WBC C.le A A') :
    wI 𝐲 A' = 𝐫 (wI 𝐱 A) := by
  obtain ⟨mem, -, ns, -⟩ := AutomorphicTensorProduct.places k k' d s σ η C hd (𝐱).v
  have l : (𝐱).IsLocalExtension 𝐲 := ⟨C.le, rfl⟩
  have D := bct.D_eq C.le hP (bct.loc_of_split C.le hP (by_contra fun n => (ns.1 n).elim fun w e =>
    o (e.trans (congrArg _ (Finset.mem_singleton.1 (e.le ((mem _).2 (PolarisedDeformation.ke.under_place_point_of_le k k' P hP C.le)))).symm))))
  obtain ⟨B', b, w, ex⟩ := SolubleTowers.SupercuspidalSplitTempered.exists_unitary_weakBaseChange_and_exBC (CyclicBaseChange.C.arthurClozel_totallyComplex k k' d s σ η C hd IsTotallyComplex.complexEmbedding_not_isReal).2.1 A u
  obtain rfl : A' = B' := BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ _ _ _ u' b (by filter_upwards [h, w] with w a b; rw [a, b])
  refine (LocalLanglandsCorrespondence.exT Top.localLanglands_supercuspidal BaseChangeAndInduction.Main.glob M.rt M.rs 𝐱 𝐲 l A A' D ex).trans (funext fun g => ?_)
  by_cases m : g ∈ (𝐲).W
  · rw [restrictConjCharacter_of_mem m]; simp
  · rw [restrictConjCharacter_of_not_mem m]; exact bct.wI_eq_zero_of_notMem Top.localLanglands_supercuspidal M.rs _ _ fun h => m ((tr.W_eq l D).le h)

theorem res_eta (hd : d.Prime) (o : ov C.le (𝐱).v = {(𝐲).v}) (j : ℕ) : 𝐫 (θ * chQ 𝐱 (lch η (𝐱).v ^ j :)) = 𝐫 θ := (BaseChangeParameter₂.step C hP hd o).res θ j

theorem dim_eq_of_res (hd : d.Prime) (o : ov C.le (𝐱).v = {(𝐲).v}) {m} (h : IrC 𝐱 n θ) (h' : IrC 𝐱 m φ) (ne : m1 𝐲 (𝐫 θ * dv (𝐫 φ)) ≠ 0) : n = m :=
  ((BaseChangeParameter₂.step C hP hd o).exists_tw h h' ne).1

theorem BaseChangeParameter₂.innerProduct_congr {x y : Pt} (e : Cl x = Cl y) {M N : Multiset (Cl x)} {M' N' : Multiset (Cl y)} {f : Cl x → Cl x} {g : Cl y → Cl y}
    (a : HEq M M') (b : HEq N N') (c : HEq f g) : ip M (N.map f) = ip M' (N'.map g) := by
  classical
  have : ∀ (α β : Type 1) [DecidableEq α] [DecidableEq β], α = β → ∀ (M N : Multiset α) (M' N' : Multiset β) (f : α → α) (g : β → β), HEq M M' → HEq N N' → HEq f g →
      (M.map fun a => (N.map f).count a).sum = (M'.map fun a => (N'.map g).count a).sum := by
    rintro α _ _ _ rfl M N _ _ f _ rfl rfl rfl; congr!
  exact @this _ _ (_) (_) e M N M' N' f g a b c

set_option maxHeartbeats 1000000 in
theorem BaseChangeParameter₂.ip_sP_eq_ip_supI (A B : Isob k) (μ : Chr 𝐱) (ν : Chr (ptV k (𝐱).v)) (e : ∀ a, μ a = ν a) :
    ip (sP A P hP) ((sP B P hP).map (BaseChangeAndInduction.tw μ)) = ip (isobaricSupport (k := k) A (𝐱).v) ((isobaricSupport (k := k) B (𝐱).v).map (BaseChangeAndInduction.tw ν)) := by
  obtain rfl : μ = ν := MonoidHom.ext e
  refine BaseChangeParameter₂.innerProduct_congr ?_ ?_ ?_ ?_
  · rfl
  · exact heq_of_eq (tg.localSupport_eq_isobaricSupport A P hP)
  · exact heq_of_eq (tg.localSupport_eq_isobaricSupport B P hP)
  · exact HEq.rfl

set_option maxHeartbeats 1000000 in
theorem pair_eq (hd : d.Prime) (o : ov C.le (𝐱).v = {(𝐲).v}) (a : AutomorphicTensorProduct.Unit A) (a' : AutomorphicTensorProduct.Unit A') (hA : WBC C.le A A')
    (b : AutomorphicTensorProduct.Unit B) (b' : AutomorphicTensorProduct.Unit B') (hB : WBC C.le B B') {χ : Chr 𝐱} (c : Continuous χ) :
    m1 𝐲 (wI 𝐲 A' * dv (wI 𝐲 B' * 𝐫 (chQ 𝐱 χ))) = m1 𝐲 (𝐫 (wI 𝐱 A) * dv (𝐫 (wI 𝐱 B) * 𝐫 (chQ 𝐱 χ))) := by
  have S := BaseChangeParameter₂.step C hP hd o
  obtain ⟨μ, S, e⟩ : ∃ μ : Chr 𝐱, BaseChangeParameter₂.Step 𝐱 𝐲 μ d ∧ ip (sP A' P hP) ((sP B' P hP).map (BaseChangeAndInduction.tw (χ.comp (LocalCoefficients.BaseChangeRankOne.nmP 𝐱 𝐲 S.le.1)))) =
      ∑ j ∈ Finset.range d, ip (sP A P hP) ((sP B P hP).map (BaseChangeAndInduction.tw (χ * μ ^ j))) :=
    by
    have h := (((BaseChangeAndInduction.Main.locN k k' d s σ η C hd _ _ o).1 A A' a a' hA).2.2 B B' χ b b' c hB).1
    refine ⟨_, S, .trans ?_ (h.trans (Finset.sum_congr rfl fun j _ => .symm ?_))⟩
    · refine BaseChangeParameter₂.ip_sP_eq_ip_supI hP A' B' _ _ fun _ => ?_; rfl
    · refine BaseChangeParameter₂.ip_sP_eq_ip_supI hP A B _ _ fun _ => ?_; rfl
  have ip : ∀ {k : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField k] (A B : Isob k) (χ : Chr (PolarisedDeformation.pt k P hP)), Continuous χ →
      ip (sP A P hP) ((sP B P hP).map (BaseChangeAndInduction.tw χ)) = m1 (PolarisedDeformation.pt k P hP) (wI (PolarisedDeformation.pt k P hP) A * dv (wI (PolarisedDeformation.pt k P hP) B * chQ _ χ)) := fun A B χ c => by
    rw [bct.wI_eq_sum_wc_sP Top.localLanglands_supercuspidal BaseChangeAndInduction.Main.glob M.rs hP A, bct.wI_eq_sum_wc_sP Top.localLanglands_supercuspidal BaseChangeAndInduction.Main.glob M.rs hP B]
    exact BaseChangeParameter₂.innerProduct_twist_eq_trivialMultiplicity (LocalCoefficients.Loc.WeilGroupRankOne.psi.std _).2 (bct.supercuspidal_supI BaseChangeAndInduction.Main.glob A _) (bct.supercuspidal_supI BaseChangeAndInduction.Main.glob B _) c
  have ic := fun A => (bct.exists_ic_wI Top.localLanglands_supercuspidal M.rs 𝐱 A).choose_spec
  rw [← BaseChangeParameter₂.res_mul, S.pair (ic A) (ga.isWeilChar_mul (ic B) (ga.isCharacter_chQ c)), ga.restrict_reciprocityChar_eq_comp_norm S.le χ S.le.1, ← ip A' B' _ (c.comp (LocalCoefficients.BaseChangeRankOne.continuous_nmP S.le)), e]
  exact Finset.sum_congr rfl fun j _ => by rw [ip A B (χ * μ ^ j) (c.mul (S.cont.pow j)), ga.reciprocityChar_mul, mul_assoc]

end ArtinSoluble.X.CyclicBaseChange₂
