import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.DicksonUnipotent
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.PotentialModularity
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.ResidualPotentialModularity
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.LargeSplitPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.Adequacy.DihedralCase
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (Sph UnramifiedWithFrobeniusCharpoly Big)
open EllipticTateModule (SplC)
open EllipticTateModule.TeichmullerQuadraticTwisting (nat_smul_mem off_smul)
open TotallyRealModularity.PotentialModularityFields₂
open TotallyRealModularity.SolubleFieldChebotarev (max_smul)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.D
namespace f
variable {l : ℕ} [Fact l.Prime]

theorem residue_eq_zero_of_norm_lt_one₆ {x : Ol l} (h : ‖(x : Ql l)‖ < 1) : residue (Ol l) x = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, rfl⟩
  have e : ‖((u : Ol l) : Ql l)‖ * ‖(((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l)‖ = 1 := by
    rw [← norm_mul]
    have := congrArg (fun z : Ol l => (z : Ql l)) u.mul_inv
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at this
    rw [this, norm_one]
  have b := mem_padicClosureIntegers_iff_norm_le_one₂.1 ((u⁻¹ : (Ol l)ˣ) : Ol l).2
  nlinarith [norm_nonneg ((u : Ol l) : Ql l), norm_nonneg (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l)]

theorem red_near {R : Rep 2 (Ol l)} {g : G} (h : ∀ i j, ‖((gen R g).val - 1) i j‖ ≤ ‖(l : Ql l)‖) : red R g = 1 := by
  have e : (gen R g).val - 1 = (algebraMap (Ol l) (Ql l)).mapMatrix ((R g).val - 1) := by
    rw [map_sub, map_one]; rfl
  apply Units.ext
  ext i j
  have h1 : residue (Ol l) (((R g).val - 1) i j) = 0 := residue_eq_zero_of_norm_lt_one₆ (by
    have := h i j
    rw [e] at this
    exact this.trans_lt (norm_natCast_lt_one_and_ne_zero (l := l)).1)
  rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h1
  refine h1.trans ?_
  by_cases c : i = j <;> simp [Matrix.one_apply, c]

theorem big_iso {L : Fld} {H : Subgroup G} {a b : Rep 2 (kl l)} (le : Gal L ⊓ Gal (cyc l) ≤ H) (i : Iso H a b)
    (h : Big L a) : Big L b := by
  obtain ⟨X, hX⟩ := i
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨PolarisedDeformation.mm1.irr_iso ⟨X, fun g hg => hX g (le hg)⟩ h1, ?_, h3⟩
  have e : b '' (Gal L ⊓ Gal (cyc l) : Subgroup G) =
      (fun g => X * g * X⁻¹) '' (a '' (Gal L ⊓ Gal (cyc l) : Subgroup G)) := by
    rw [Set.image_image]
    exact Set.image_congr fun g hg => hX g (le hg)
  rw [e]
  exact TameTaylorWilesSystems.Ad.adequate_conj _ X h2

theorem charpoly_map_residue_eq_of_iso {H : Subgroup G} {T R : Rep 2 (Ol l)} (i : Iso H (red T) (red R)) {g : G} (hg : g ∈ H) :
    (T g).val.charpoly.map (residue (Ol l)) = (red R g).val.charpoly := by
  obtain ⟨X, hX⟩ := i
  rw [hX g hg, Units.val_mul, Units.val_mul, Matrix.coe_units_inv X, Matrix.charpoly_units_conj, ← Matrix.charpoly_map]
  rfl

theorem tr_iso {H : Subgroup G} {a b : Rep 2 (kl l)} (i : Iso H a b) {g : G} (hg : g ∈ H)
    (h : (a g).val.trace = 0) : (b g).val.trace = 0 := by
  obtain ⟨X, hX⟩ := i
  rw [hX g hg, Units.val_mul, Units.val_mul, Matrix.trace_units_conj, h]
end f
open f

theorem liftingStepReduction_holds : LiftingStepReduction := by
  rintro ⟨C, hL⟩ iw tw uni
  refine ⟨C + 5, ?_⟩
  intro l _ F F' _ ι π₀ T R S B hC gF tF uF w₀ hl rT rR ⟨B₀, hT⟩ ⟨B₁, hU⟩ dR iTR hS hBig
  have lp : l.Prime := Fact.out
  have l2 : l ≠ 2 := by omega
  have := tF.2
  obtain ⟨N₁, fN₁, bc⟩ := iw F' π₀ w₀
  obtain ⟨N₂, fN₂, near⟩ := TotallyRealModularity.Pg.near_of rR
  let ok : Ideal Zb → Prop := fun P => Sph π₀ P ∧ Unram F' P R
  let U : Set (Ideal Zb) := {P | P.IsMaximal ∧ (l : Zb) ∉ P ∧ ¬ ∀ x ∈ Gal F, ok (x • P)}
  have fU : ∀ P ∈ U, ¬ Off (B₀ ∪ B₁) P := fun P hP o => hP.2.2 fun x _ => by
    obtain ⟨o0, o1⟩ := ModularityQuadraticParameters.off_union ((off_smul x).2 o)
    have m := max_smul hP.1 x
    exact ⟨(hT _ m o0).1, hU _ m o1⟩
  have iU : ∀ P ∈ U, ∀ g ∈ Gal F, g • P ∈ U := fun P hP g hg =>
    ⟨max_smul hP.1 g, fun h => hP.2.1 ((nat_smul_mem _ _).1 h), fun h => hP.2.2 fun x hx => by
      simpa [← mul_smul] using h (x * g⁻¹) (mul_mem hx (inv_mem hg))⟩
  have out : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (l : Zb) ∉ P → ok P := fun P m h h' => by
    simpa using not_not.1 (fun c => h ⟨m, h', c⟩) 1 (one_mem _)
  obtain ⟨K, E₀, gK, kK, bs, uK, sp, dS, lU⟩ := tw l F F' ((N₁ ⊔ N₂) ⊔ cyc (l ^ 2)) S U (B ∪ (B₀ ∪ B₁)) lp l2 tF gF uF
    (fd_sup (fd_sup fN₁ fN₂) (fd_cyc (pow_pos lp.pos 2)))
    (Set.disjoint_left.2 fun P a b => b.2.2 fun x hx => by
      have a' := (hS P a).2.2.2.2.2.2 x hx
      exact ⟨(hS _ a').2.2.2.2.1, (hS _ a').2.2.2.2.2.1⟩)
    (fun P hP => hP.elim (fun h => ⟨(hS P h).1, (hS P h).2.1, fun o => (hS P h).2.2.1 (ModularityQuadraticParameters.off_union o).1⟩)
      fun h => ⟨h.1, h.2.1, fun o => fU P h (ModularityQuadraticParameters.off_union o).2⟩)
    (fun P h => (hS P h).2.2.2.2.2.2) iU fun P h => (hS P h).2.2.2.1
  have nK : NumberField K := { to_finiteDimensional := bs.1.1 }
  have := bs.1.2
  obtain ⟨π', w, wb, hπ⟩ := bc K kK
  have iq : ImaginaryQuadratic E₀ := by
    obtain ⟨d, δ, a, b, c⟩ := bs.2.1
    exact ⟨d, δ, by omega, b, c⟩
  have fE := iq.fd
  have fK : FiniteDimensional ℚ K := bs.1.1
  have le : Gal K ≤ Gal F' := Gal_anti kK
  have lN : ∀ P ∈ U, ∀ M : Fld, M ≤ (N₁ ⊔ N₂) ⊔ cyc (l ^ 2) → loc K P ≤ Gal M := fun P h M le' =>
    ((lU P h).trans inf_le_left).trans (Gal_anti le')
  have nr : ∀ P ∈ U, ∀ g ∈ loc K P, ∀ i j, ‖((gen R g).val - 1) i j‖ ≤ ‖(l : Ql l)‖ := fun P h g hg i j =>
    near g ⟨le hg.2, lN P h _ (le_sup_right.trans le_sup_left) hg⟩ i j
  have lv : IsAuxiliaryLevelSet l K E₀ U := ⟨fun P h => h.1, fun P h => h.2.1, ⟨_, fU⟩, fun P h g hg => iU P h g (Gal_anti gK.1 hg),
    fun P h => (lU P h).trans inf_le_right, fun P h => lN P h _ le_sup_right⟩
  have lev : Lev U π' := ⟨w, fun P m h => by
      by_cases h' : (l : Zb) ∈ P
      · exact (hπ P m).1 (hl P m h').1
      · exact (hπ P m).1 (out P m h h').1,
    fun P h => (hπ P h.1).2 ((inf_le_inf_right _ (Ine_le_Dec P)).trans (lN P h _ (le_sup_left.trans le_sup_left)))⟩
  have uL : UnramIn l (K ⊔ E₀) := unram_sup uK fun P a b => (Ine_le_Dec P).trans (sp P a b)
  have kL : F' ≤ K ⊔ E₀ := kK.trans le_sup_left
  obtain ⟨bg, c, hc, e1, e2⟩ := hBig (K ⊔ E₀) (fd_sup bs.1.1 fE) kL uL dS
  have tg : ModularityLiftingTarget K E₀ U R := ⟨rR.mono le, fun g hg => dR g (le hg), fun P m h h' g hg => (out P m h h').2 g ⟨hg.1, le hg.2⟩,
    fun P m h => TotallyRealModularity.Pg.box_up bs.1.1 kK (hl P m h).2, fun P h g hg => red_near (nr P h g hg),
    fun P h g hg => TotallyRealModularity.Pg.uni_of (uni 2 l K P R l2 h.1 h.2.1 (rR.mono (loc_le.trans le)) (nr P h) g hg),
    big_iso (inf_le_left.trans (Gal_anti kL)) iTR bg, c, hc, e1, tr_iso iTR (Gal_anti kL hc) e2⟩
  have cg : HeckeCongruentAlmostEverywhere ι π' (red R) := by
    obtain ⟨B₄, hB₄⟩ := TotallyRealModularity.SolubleFieldChebotarev.up kK wb ι rT
    refine ⟨B₀ ∪ B₄, fun P m o => ?_⟩
    obtain ⟨o0, o4⟩ := ModularityQuadraticParameters.off_union o
    obtain ⟨s, fr⟩ := hT P m o0
    refine ⟨(hπ P m).1 s, fun φ hφ => ⟨(T φ⁻¹).val.charpoly, ?_, charpoly_map_residue_eq_of_iso iTR (le (inv_mem hφ.1))⟩⟩
    rw [← hB₄ P m o4 fr φ hφ, ← Matrix.charpoly_map]
    rfl
  obtain ⟨π, lev', fr⟩ := hL l K E₀ ι U π' R bs (by omega) uK sp lv tg lev cg
  obtain ⟨B₂, hB₂⟩ := lv.fin
  refine ⟨K, E₀, nK, π, gK, kK, bs.1, iq, dS, lev'.1, insert l B₂, fun P hP o hd => ?_⟩
  have nU : P ∉ U := fun h => hB₂ P h fun p hp => o p (Finset.mem_insert_of_mem hp)
  have nl : (l : Zb) ∉ P := o l (Finset.mem_insert_self _ _) lp
  exact ⟨lev'.2.1 P hP nU, fr P hP nU nl hd⟩
end TotallyRealModularity.D
