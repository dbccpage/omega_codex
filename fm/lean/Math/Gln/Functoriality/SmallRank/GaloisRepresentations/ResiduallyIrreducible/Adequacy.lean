import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CurveStepStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Adequacy.CocyclesModuloScalars
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.TeichmullerLift
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.SubgroupsNormalizedBySL2
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.AnyResidueField
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.AuxiliaryPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.TwistedMonodromy
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.FibreDeterminant
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.ResidualDeterminant
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TwoCharacterSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.SolubleField
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.FrobeniusSquareRoots
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.RegularWeightLemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.DihedralCase
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.AutomorphicDatum
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.PotentialModularity
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AnyWeightComparison
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResiduallyIrreducible.FiniteOrderTwist
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.TwistingCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CharacteristicZeroLift
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CocycleLift
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.CyclotomicTwist
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResiduallyIrreducible.Dickson
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResiduallyIrreducible.StableLines
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResiduallyIrreducible.InfinitesimalCharacterTwist
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResiduallyIrreducible.IntegralHeckeEigenvalues
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResiduallyIrreducible.ResidueFieldComparison
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.SubgroupsGL2
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.LocalKummerTheory
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace DworkFamily.F.PrimeToEllAdequacy

theorem burnside_span_subgroup_eq_top {m : ℕ} {A : Type} [Field A] [IsAlgClosed A] (hm : 0 < m) (H : Subgroup (GL (Fin m) A))
    (h : ∀ V : Submodule A (Fin m → A), (∀ g ∈ H, ∀ v ∈ V, (g : GL (Fin m) A).val *ᵥ v ∈ V) →
      V = ⊥ ∨ V = ⊤) :
    Submodule.span A ((fun g : GL (Fin m) A => g.val) '' (H : Set (GL (Fin m) A))) = ⊤ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let S : Subalgebra A (Module.End A (Fin m → A)) :=
    Algebra.adjoin A ((fun g : GL (Fin m) A => Matrix.toLin' g.val) '' (H : Set (GL (Fin m) A)))
  have hS : ∀ g ∈ H, Matrix.toLin' (g : GL (Fin m) A).val ∈ S :=
    fun g hg => Algebra.subset_adjoin ⟨g, hg, rfl⟩
  have : IsSimpleModule S (Fin m → A) := by
    refine (isSimpleModule_iff _ _).2 ⟨fun V => ?_⟩
    rcases h (V.restrictScalars A) (fun g hg v hv => V.smul_mem ⟨_, hS g hg⟩ hv) with h1 | h1
    · left; simpa using h1
    · right; simpa using h1
  have : Module.Finite (Module.End S (Fin m → A)) (Fin m → A) :=
    Module.Finite.of_restrictScalars_finite A _ _
  have schur : ∀ c : Module.End S (Fin m → A), ∃ a : A, ∀ v, c v = a • v := fun c => by
    obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (c.restrictScalars A)
    refine ⟨a, ?_⟩
    have inv : ∀ g ∈ H, ∀ v ∈ Module.End.eigenspace (c.restrictScalars A) a,
        (g : GL (Fin m) A).val *ᵥ v ∈ Module.End.eigenspace (c.restrictScalars A) a := by
      intro g hg v hv
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      have e := c.map_smul (⟨_, hS g hg⟩ : S) v
      have e1 : (c.restrictScalars A) (g.val *ᵥ v) = g.val *ᵥ (c.restrictScalars A) v := e
      rw [e1, hv, Matrix.mulVec_smul]
    rcases h (Module.End.eigenspace (c.restrictScalars A) a) inv with h1 | h1
    · exact absurd h1 (Module.End.hasEigenvalue_iff.1 ha)
    · intro v
      have : v ∈ Module.End.eigenspace (c.restrictScalars A) a := h1 ▸ Submodule.mem_top
      simpa using Module.End.mem_eigenspace_iff.1 this
  have key : ∀ f : Module.End A (Fin m → A), f ∈ S := fun f => by
    obtain ⟨s, hs⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := S) (M := Fin m → A)
      { toFun := f, map_add' := f.map_add, map_smul' := fun c v => by
          obtain ⟨a, hc⟩ := schur c
          simp [hc] }
    have : f = s := LinearMap.ext fun v => (LinearMap.congr_fun hs v).symm
    exact this ▸ s.2
  set W := Submodule.span A ((fun g : GL (Fin m) A => g.val) '' (H : Set (GL (Fin m) A))) with hW
  refine eq_top_iff.2 fun X _ => ?_
  have hmul : ∀ g ∈ H, ∀ Y ∈ W, (g : GL (Fin m) A).val * Y ∈ W := fun g hg Y hY => by
    induction hY using Submodule.span_induction with
    | mem x hx => obtain ⟨g', hg', rfl⟩ := hx
                  exact Submodule.subset_span ⟨_, H.mul_mem hg hg', by simp⟩
    | zero => simp
    | add x y _ _ a b => rw [mul_add]; exact add_mem a b
    | smul a x _ b => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ b
  have h1 : (1 : Matrix (Fin m) (Fin m) A) ∈ W := Submodule.subset_span ⟨1, H.one_mem, by simp⟩
  have h2 : ∀ f ∈ S, ∀ Y ∈ W, LinearMap.toMatrix' f * Y ∈ W := fun f hf => by
    induction hf using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨g, hg, rfl⟩ := hx; simpa using hmul g hg
    | algebraMap a => intro Y hY; simpa [Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem _ a hY
    | add x y _ _ a b => intro Y hY; rw [map_add, add_mul]; exact add_mem (a Y hY) (b Y hY)
    | mul x y _ _ a b => intro Y hY; rw [LinearMap.toMatrix'_mul, mul_assoc]; exact a _ (b Y hY)
  simpa using h2 _ (key (Matrix.toLin' X)) 1 h1

end DworkFamily.F.PrimeToEllAdequacy

namespace DworkFamily.F
open TameTaylorWilesSystems.Ad

theorem adequate_of_irreducible_of_coprime_order : AdequateOfCoprimeOrder := by
  intro l n _ H hf hc hl hI
  have ix : ¬ l ∣ (⊥ : Subgroup _).relIndex H := by rwa [Subgroup.relIndex_bot_left]
  obtain ⟨_, _, _, ad, _⟩ := as_of H (fun c h => hom_res ix h fun g hg => by
      have := h 1 H.one_mem 1 H.one_mem
      rw [Subgroup.mem_bot.1 hg]; simpa using this)
    (fun c h => cob_res ix h (cob_bot h)) (by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Subsingleton.elim _ _
      · refine eq_top_mono (Submodule.span_mono ?_) (PrimeToEllAdequacy.burnside_span_subgroup_eq_top hn H hI)
        rintro _ ⟨g, hg, rfl⟩
        exact ⟨g, hg, rfl, fun d => hc (d.trans (Subgroup.orderOf_dvd_natCard H hg))⟩)
  exact ad

end DworkFamily.F

end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace TotallyRealModularity.LargeImageAdequacy.AdequateLargeImage
open Matrix TotallyRealModularity.SubgroupsNormalizedBySLTwo
variable {k : Type} [Field k] {F : Subfield k}

lemma char_root {l : ℕ} [Fact l.Prime] [CharP k l] {x : k} (e : x ^ l = 1) : x = 1 := by
  have : (x - 1) ^ l = 0 := by rw [sub_pow_char, e, one_pow, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff (Fact.out : l.Prime).ne_zero |>.1 this)

theorem adequate_of_between_SL2_scalar_GL2 (l : ℕ) [Fact l.Prime] [CharP k l] (h30 : (30 : k) ≠ 0) [Finite F] {H : Subgroup (GL (Fin 2) k)}
    [fin : Finite H] (hle : S0 F ≤ H) (hH : ∀ h ∈ H, ∃ (c : k) (s : GL (Fin 2) F), h.val = c • (mp F s).val) :
    ResidualImage.Adequate H := by
  have c2 : ∀ {h : GL (Fin 2) k} {c s}, h.val.det = 1 → h.val = c • (mp F s).val → c ^ 2 ∈ F := fun {h c s} d e => by
    rw [e, det_smul, mp_det, Fintype.card_fin] at d
    rw [eq_inv_of_mul_eq_one_left d]
    exact inv_mem (s.val.det).2
  have nm : ((S0 F).subgroupOf H).Normal := ⟨fun u hu g => by
    obtain ⟨v, hv, ev⟩ := hu
    obtain ⟨c, s, e⟩ := hH g.1 g.2
    obtain ⟨z, hz, e⟩ := cen e
    refine ⟨s * v * s⁻¹, (MonoidHom.normal_ker _).conj_mem v hv s, ?_⟩
    show _ = g.1 * u.1 * g.1⁻¹
    have ev : mp F v = u.1 := ev
    rw [map_mul, map_mul, map_inv, e, ev]
    calc _ = mp F s * u.1 * (mp F s)⁻¹ * z * z⁻¹ := by group
      _ = _ := by rw [Subgroup.mem_center_iff.1 hz]; group⟩
  have ind : ¬ l ∣ (S0 F).relIndex H := fun hd => by
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H ⧸ (S0 F).subgroupOf H) l hd
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have gl : (g : H ⧸ (S0 F).subgroupOf H) ^ l = 1 := by rw [← hx]; exact pow_orderOf_eq_one _
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, Subgroup.coe_pow, mem_S0_iff] at gl
    have d : g.1.val.det = 1 := char_root (l := l) (by
      rw [← Matrix.det_pow, ← Units.val_pow_eq_pow_val]; exact gl.1)
    have : (g : H ⧸ (S0 F).subgroupOf H) ^ 2 = 1 := by
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, Subgroup.coe_pow, mem_S0_iff]
      obtain ⟨c, s, e⟩ := hH g.1 g.2
      refine ⟨by rw [Units.val_pow_eq_pow_val, Matrix.det_pow, d, one_pow], fun a b => ?_⟩
      rw [Units.val_pow_eq_pow_val, e, smul_pow, ← Units.val_pow_eq_pow_val, ← map_pow]
      exact mul_mem (c2 d e) ((s ^ 2).val a b).2
    have := orderOf_dvd_of_pow_eq_one this
    rw [hx] at this
    exact n2 h30 (by exact_mod_cast (CharP.cast_eq_zero_iff k l 2).2 this)
  obtain ⟨h1, h2⟩ := ResidualImage.H1_pair l le_rfl hle ind rootData_S0.simple (rootData_S0.keyHom (r5 h30))
  exact ⟨fin, h1, h2, ((gs (F := F) h30).conj 1 (by rintro _ ⟨x, hx, rfl⟩; simpa using hle hx)).traceCond⟩

variable {l : ℕ} [Fact l.Prime]

def imS {K : Subgroup G} {ρb : Rep 2 (kl l)} (hm : IsHom K ρb) : Subgroup (GL (Fin 2) (kl l)) where
  carrier := ρb '' K
  one_mem' := ⟨1, one_mem _, by simpa using hm 1 (one_mem _) 1 (one_mem _)⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_mem ha hb, hm a ha b hb⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    have r1 : ρb 1 = 1 := by simpa using hm 1 (one_mem _) 1 (one_mem _)
    refine ⟨a⁻¹, inv_mem ha, eq_inv_of_mul_eq_one_left ?_⟩
    rw [← hm _ (inv_mem ha) _ ha, inv_mul_cancel, r1]

theorem adequate_of_large_image {K : Subgroup G} {ρb : Rep 2 (kl l)} {k₀ : Subfield (kl l)} {Y : GL (Fin 2) (kl l)} (hl : 7 ≤ l)
    (hm : IsHom K ρb) (fi : (ρb '' K).Finite) (h : G.HasLargeImage₂ K ρb k₀ Y) : Adequate (ρb '' K) := by
  have := h.fin
  have : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
  let H : Subgroup (GL (Fin 2) (kl l)) := (imS hm).comap (MulAut.conj Y).toMonoidHom
  have hmem : ∀ y, y ∈ H ↔ Y * y * Y⁻¹ ∈ ρb '' K := fun y => Iff.rfl
  have key : ρb '' K = (fun g => Y * g * Y⁻¹) '' (H : Set (GL (Fin 2) (kl l))) := by
    ext x
    refine ⟨fun hx => ⟨Y⁻¹ * x * Y, (hmem _).2 (by simpa [mul_assoc] using hx), by simp [mul_assoc]⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    exact (hmem y).1 hy
  have fH : Finite H := by
    have := fi.to_subtype
    exact Finite.of_injective (fun y : H => (⟨Y * y.1 * Y⁻¹, (hmem _).1 y.2⟩ : ρb '' K)) fun a b e =>
      Subtype.ext (by simpa using congrArg Subtype.val e)
  refine key ▸ TameTaylorWilesSystems.Ad.adequate_conj _ Y (GaloisComparison.adequate_of _ (adequate_of_between_SL2_scalar_GL2 l (h30 hl) (F := k₀) ?_ ?_))
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨g, hg, e⟩ := h.sl s (mem_Sg_iff_det_eq_one.1 hs)
    exact (hmem _).2 ⟨g, hg, e⟩
  · intro y hy
    obtain ⟨g, hg, e⟩ := (hmem y).1 hy
    obtain ⟨c, s, e'⟩ := h.pr g hg
    refine ⟨c, s, ?_⟩
    have : y = Y⁻¹ * ρb g * Y := by rw [e]; group
    rw [this, Units.val_mul, Units.val_mul, e', ps_eq, ps_def, Matrix.mul_smul, Matrix.smul_mul, ← Units.val_mul,
      ← Units.val_mul]
    congr 2; group
end TotallyRealModularity.LargeImageAdequacy.AdequateLargeImage
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
open PolarisedDeformation (Big)
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity
open LargeImageAdequacy.AdequateLargeImage

theorem adqIrOf : ResiduallyIrreducible.IrreducibleAdequateImplication := by
  intro dick lg ad l _ L ρb hl fL z irr
  have hm : IsHom (Gal L ⊓ Gal (cyc l)) ρb := fun a ha b hb => z.1 a ha.1 b hb.1
  have fi : (ρb '' (Gal L ⊓ Gal (cyc l) : Subgroup G)).Finite :=
    (D.b.fin_im fL z).subset (Set.image_mono fun _ h => h.1)
  have fS : Finite (imS hm) := fi.to_subtype
  have irS : ∀ V : Submodule (kl l) (Fin 2 → kl l), (∀ h ∈ imS hm, ∀ v ∈ V, h.val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤ :=
    fun V hV => irr V fun g hg v hv => hV _ ⟨g, hg, rfl⟩ v hv
  refine ⟨irr, ?_, fun e => by omega⟩
  by_cases d : l ∣ Nat.card (imS hm)
  · obtain ⟨Y, hY⟩ := dick l (imS hm) hl fS d irS
    obtain ⟨k₀, Y', h⟩ := lg l _ ρb Y hl hm fi fun s ds es => by
      obtain ⟨g, hg, e⟩ := hY s ds es
      exact ⟨g, hg, by rw [e]; group⟩
    exact adequate_of_large_image hl hm fi h
  · exact ad l 2 (imS hm) fS d (by omega) irS
end TotallyRealModularity
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄)
open DworkFamily (K0)
open DworkFamily.M (HasFrobeniusFixedEntries)
open TotallyRealModularity.D.p (K0_le normal_K0 cyc_ab exists_rational_over_finite_field tr_F1)
open TotallyRealModularity.D.q
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.Rb
variable {l N : ℕ} [Fact l.Prime]

theorem sol_ab {A : Type} [Group A] (K H M : Subgroup A) [K.Normal] [H.Normal] (s : Group.IsSolvable (A ⧸ K))
    (h : K ⊓ M ≤ H) (hc : ∀ a b : A, a * b * a⁻¹ * b⁻¹ ∈ M) : Group.IsSolvable (A ⧸ H) := by
  obtain ⟨n, e⟩ := (Group.isSolvable_def _).1 s
  have d : derivedSeries A n ≤ K := by
    have m := map_derivedSeries_eq (QuotientGroup.mk'_surjective K) n
    rw [e] at m
    intro x hx
    have : (QuotientGroup.mk' K) x ∈ (derivedSeries A n).map (QuotientGroup.mk' K) := ⟨x, hx, rfl⟩
    rw [m] at this
    exact (QuotientGroup.eq_one_iff x).1 this
  have d1 : derivedSeries A (n + 1) ≤ H := by
    refine le_trans (le_inf ?_ ?_) h
    · exact (Subgroup.commutator_mono d d).trans (Subgroup.commutator_le_left K K)
    · exact Subgroup.commutator_le.2 fun a _ b _ => hc a b
  refine (Group.isSolvable_def _).2 ⟨n + 1, ?_⟩
  rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective H) (n + 1), eq_bot_iff]
  rintro _ ⟨x, hx, rfl⟩
  exact (QuotientGroup.eq_one_iff x).2 (d1 hx)

theorem sol_K0 {F F' : Fld} (h0 : 0 < N) (s : SolStep F F') : SolStep F (F' ⊔ K0 N 2 (N - 1)) := by
  have gF := WeilDeligneTheory.SolStep.galOver s
  obtain ⟨le, fd, nm, sv⟩ := s
  have := fd_cyc h0
  have gB : GalOver F (F' ⊔ K0 N 2 (N - 1)) := Pg.go_sup gF fun g _ => normal_K0 g
  have nB : ((Gal (F' ⊔ K0 N 2 (N - 1))).subgroupOf (Gal F)).Normal := ⟨fun a ha g => by
    rw [Subgroup.mem_subgroupOf] at ha ⊢
    exact gB.2 g g.2 a ha⟩
  refine ⟨le.trans le_sup_left, fd_sup fd (PolarisedDeformation.hf.fd_le K0_le), nB, ?_⟩
  refine sol_ab _ _ ((Gal (K0 N 2 (N - 1))).subgroupOf (Gal F)) sv (fun g hg => ?_) fun a b => ?_
  · exact Subgroup.mem_subgroupOf.2 (mem_Gal_sup.2 ⟨Subgroup.mem_subgroupOf.1 hg.1, Subgroup.mem_subgroupOf.1 hg.2⟩)
  · exact Subgroup.mem_subgroupOf.2 (by simpa using Gal_anti K0_le (cyc_ab h0 (a : G) b))

theorem tw_val (r : Rep 2 (kl l)) (θ : G → (kl l)ˣ) (g : G) : (TensorProductLifting.tw r θ g).val = (θ g : kl l) • (r g).val := by
  simp only [TensorProductLifting.tw, TensorProductLifting.dg, Units.val_mul]
  rw [Matrix.smul_eq_diagonal_mul]

theorem tw_fz {H : Subgroup G} {r : Rep 2 (kl l)} {θ : G → (kl l)ˣ} (hr : IsOpenKernelHom H r) (hθ : IsOpenKernelHom H θ) : IsOpenKernelHom H (TensorProductLifting.tw r θ) := by
  obtain ⟨mr, A, fA, kA⟩ := hr
  obtain ⟨mθ, B, fB, kB⟩ := hθ
  refine ⟨fun a ha b hb => Units.ext ?_, A ⊔ B, fd_sup fA fB, fun g hg => Units.ext ?_⟩
  · rw [Units.val_mul, tw_val, tw_val, tw_val, mr a ha b hb, mθ a ha b hb, Units.val_mul, Units.val_mul,
      smul_mul_smul_comm]
  · obtain ⟨a, b⟩ := mem_Gal_sup.1 hg.2
    rw [tw_val, kA g ⟨hg.1, a⟩, kB g ⟨hg.1, b⟩]
    simp

def residualCyclotomicUnit (g : G) : (kl l)ˣ := Units.map (PrimeFieldRepresentation.io l).toMonoidHom (modCyclotomicCharacter l g)
theorem val_residualCyclotomicUnit (g : G) : (residualCyclotomicUnit (l := l) g : kl l) = TotallyRealModularity.G.ek l g := PrimeFieldRepresentation.io_eb_eq_ek g
theorem residualCyclotomicUnit_mul (a b : G) : residualCyclotomicUnit (l := l) (a * b) = residualCyclotomicUnit a * residualCyclotomicUnit b := by simp [residualCyclotomicUnit]

def invCyclotomicMulDet (ρb : Rep 2 (kl l)) (g : G) : (kl l)ˣ := (residualCyclotomicUnit g * Matrix.GeneralLinearGroup.det (ρb g))⁻¹

theorem fz_invCyclotomicMulDet {F : Fld} {ρb : Rep 2 (kl l)} (h : IsOpenKernelHom (Gal F) ρb) : IsOpenKernelHom (Gal F) (invCyclotomicMulDet ρb) := by
  obtain ⟨hm, M, fM, kM⟩ := h
  have := fd_cyc (Fact.out : l.Prime).pos
  refine ⟨fun a ha b hb => ?_, M ⊔ cyc l, fd_sup fM this, fun g hg => ?_⟩
  · simp only [invCyclotomicMulDet]
    rw [residualCyclotomicUnit_mul, hm a ha b hb, map_mul, mul_mul_mul_comm, mul_inv]
  · obtain ⟨a, b⟩ := mem_Gal_sup.1 hg.2
    have e : residualCyclotomicUnit (l := l) g = 1 := Units.ext (by rw [val_residualCyclotomicUnit, Units.val_one, SubgroupsNormalizedBySLTwo.ek_eq_one_iff.2 b])
    simp [invCyclotomicMulDet, e, kM g ⟨hg.1, a⟩]

theorem invCyclotomicMulDet_eq_one_of_det_eq_neg_one {ρb : Rep 2 (kl l)} {c : G} (hc : IsComplexConjugation₄ c) (d : (ρb c).val.det = -1) : invCyclotomicMulDet ρb c = 1 := by
  have e1 : TotallyRealModularity.G.ek l c = -1 := by rw [← PrimeFieldRepresentation.io_eb_eq_ek, SmoothingRotationAverages.eb_eq_neg_one_of_Cc hc, map_neg, map_one]
  rw [invCyclotomicMulDet, inv_eq_one]
  refine Units.ext ?_
  rw [Units.val_mul, val_residualCyclotomicUnit, e1]
  show -1 * (ρb c).val.det = 1
  rw [d]
  simp

theorem ek_mul_det_twist_eq_one {ρb : Rep 2 (kl l)} {ψ : G → (kl l)ˣ} {g : G} (h : ψ g ^ 2 = invCyclotomicMulDet ρb g) :
    TotallyRealModularity.G.ek l g * (TensorProductLifting.tw ρb ψ g).val.det = 1 := by
  have e : (ψ g : kl l) ^ 2 * (TotallyRealModularity.G.ek l g * (ρb g).val.det) = 1 := by
    have := congrArg Units.val (congrArg (· * (residualCyclotomicUnit g * Matrix.GeneralLinearGroup.det (ρb g))) h)
    simp only [invCyclotomicMulDet, inv_mul_cancel, Units.val_mul, Units.val_one, Units.val_pow_eq_pow_val, val_residualCyclotomicUnit] at this
    exact this
  rw [tw_val, Matrix.det_smul, Fintype.card_fin, ← e]
  ring
end TotallyRealModularity.Rb
namespace TotallyRealModularity
open TotallyRealModularity.Rb TotallyRealModularity.ResiduallyIrreducible TotallyRealModularity.D.q

theorem baseExOf : ResiduallyIrreducible.BaseExOf := by
  intro sqx che l _ F X ρb l2 tF fX gX od
  have pp : l.Prime := Fact.out
  obtain ⟨hm, N₀, fN₀, k₀⟩ := id od.fz
  obtain ⟨V, fV, le, nV, -⟩ := exists_normal' (fd_sup (fd_sup fX (fd_cyc pp.pos)) (fd_sup tF.1 fN₀))
  have XV : X ≤ V := (le_sup_left.trans le_sup_left).trans le
  have lV : cyc l ≤ V := (le_sup_right.trans le_sup_left).trans le
  have FV : F ≤ V := (le_sup_left.trans le_sup_right).trans le
  have NV : N₀ ≤ V := (le_sup_right.trans le_sup_right).trans le
  obtain ⟨F', ψ, tF', sF', dF', zψ, sq⟩ := sqx l F V (invCyclotomicMulDet ρb) l2 tF fV (nV.over FV) (fz_invCyclotomicMulDet od.fz)
    fun c hc => invCyclotomicMulDet_eq_one_of_det_eq_neg_one hc (od.odd c hc)
  have FF' : Gal F' ≤ Gal F := Gal_anti sF'.1
  have fz1 : IsOpenKernelHom (Gal F') (TensorProductLifting.tw ρb ψ) := tw_fz (TotallyRealModularity.D.p.fz_mono od.fz FF') zψ
  obtain ⟨a, a0, ha⟩ := exists_rational_over_finite_field fz1
  obtain ⟨M, M0, dj⟩ := disj (fd_sup fV sF'.2.1)
  obtain ⟨N, f, pr, lN, cM, af, ord⟩ := che l a M pp l2 a0 M0
  have N7 := pr.2
  have N0 : 0 < N := by omega
  have D : ∀ g ∈ Gal F, ∃ h, (h ∈ Gal F' ∧ h ∈ Gal (cyc N)) ∧ h⁻¹ * g ∈ Gal V := fun g hg => by
    obtain ⟨h₀, m, e⟩ := dF' g hg
    obtain ⟨y, hy, c⟩ := dj N N0 cM h₀
    obtain ⟨y1, y2⟩ := mem_Gal_sup.1 hy
    refine ⟨y⁻¹ * h₀, ⟨mul_mem (inv_mem y2) m, c⟩, ?_⟩
    have q : (y⁻¹ * h₀)⁻¹ * g = h₀⁻¹ * y * h₀⁻¹⁻¹ * (h₀⁻¹ * g) := by group
    rw [q]
    exact mul_mem (nV _ _ y1) e
  have BF : Gal F' ≤ Gal F := FF'
  refine ⟨F' ⊔ K0 N 2 (N - 1), ψ, N, f, sol_K0 N0 sF', fun g hg => ?_, TotallyRealModularity.D.p.fz_mono zψ (Gal_anti le_sup_left),
    tr_F1 N0 tF', pr, lN, ord, le_sup_right, TotallyRealModularity.D.p.fz_mono fz1 (Gal_anti le_sup_left), ⟨1, fun g hg => ?_⟩, ?_⟩
  · obtain ⟨h, ⟨m, c⟩, e⟩ := D g hg
    exact ⟨h, mem_Gal_sup.2 ⟨m, Gal_anti K0_le c⟩, Gal_anti XV e⟩
  · have gF' : g ∈ Gal F' := Gal_anti le_sup_left hg
    refine ⟨?_, ek_mul_det_twist_eq_one (sq g gF')⟩
    simpa using ha f af g gF'
  · intro W hW
    refine od.irr W fun h hh v hv => ?_
    have hF : h ∈ Gal F := hh.1
    have hl : h ∈ Gal (cyc l) := hh.2
    obtain ⟨u, ⟨m, c⟩, e⟩ := D h hF
    have uF : u ∈ Gal F := FF' m
    have ul : u ∈ Gal (cyc l) := by
      have := mul_mem hl (inv_mem (Gal_anti lV e))
      simpa using this
    have uh : u⁻¹ * h ∈ Gal F := mul_mem (inv_mem uF) hF
    have r1 : ρb (u⁻¹ * h) = 1 := k₀ _ ⟨uh, Gal_anti NV e⟩
    have r2 : ρb h = ρb u := by
      have := hm u uF _ uh
      rwa [mul_inv_cancel_left, r1, mul_one] at this
    have um : u ∈ Gal ((F' ⊔ K0 N 2 (N - 1)) ⊔ cyc N) ⊓ Gal (cyc l) :=
      ⟨mem_Gal_sup.2 ⟨mem_Gal_sup.2 ⟨m, Gal_anti K0_le c⟩, c⟩, ul⟩
    have w := W.smul_mem ((ψ u)⁻¹ : (kl l)ˣ).val (hW u um v hv)
    rw [tw_val, Matrix.smul_mulVec, smul_smul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ (ψ u).ne_zero, one_smul] at w
    rwa [r2]
end TotallyRealModularity
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄ IsValuationRingOf)
noncomputable section
namespace TotallyRealModularity.PlaceOrbitRepresentatives₂.A

theorem off_smul {B : Finset ℕ} {P : Ideal Zb} (h : Off B P) (g : G) : Off B (g • P) := fun p hp pp m =>
  h p hp pp (by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at m
    have e : g⁻¹ • (p : Zb) = p := Subtype.ext (by
      show (g⁻¹ : G) ((p : Zb) : Qb) = ((p : Zb) : Qb)
      simp)
    rwa [e] at m)

theorem dec_smul {F : Fld} {P : Ideal Zb} (h : Dec P ≤ Gal F) {s : G} (hs : s ∈ Gal F) : Dec (s • P) ≤ Gal F :=
  fun x hx => by
  have hx' : x • s • P = s • P := hx
  have m : s⁻¹ * x * s ∈ Dec P := by
    show (s⁻¹ * x * s) • P = P
    rw [mul_smul, mul_smul, hx', inv_smul_smul]
  have e : x = s * (s⁻¹ * x * s) * s⁻¹ := by group
  rw [e]
  exact mul_mem (mul_mem hs (h m)) (inv_mem hs)

theorem exists_finset_places_over_orbit_representatives (F : Fld) [NumberField F] (l : ℕ) [Fact l.Prime] : ∃ S : Finset (Ideal Zb),
    (∀ Q ∈ S, Q.IsMaximal ∧ (l : Zb) ∈ Q) ∧ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ g ∈ Gal F, ∃ Q ∈ S, P = g • Q := by
  have l0 : Ideal.span {(l : 𝓞 F)} ≠ 0 := by
    rw [Ne, Submodule.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast (Fact.out : l.Prime).ne_zero
  have fin := Ideal.finite_factors l0
  let c : IsDedekindDomain.HeightOneSpectrum (𝓞 F) → Ideal Zb := fun w =>
    if h : ∃ Q : Ideal Zb, Q.IsMaximal ∧ Q.under (𝓞 F) = w.asIdeal then h.choose else ⊥
  refine ⟨(fin.toFinset.image c).filter fun Q => Q.IsMaximal ∧ (l : Zb) ∈ Q, fun Q hQ => (Finset.mem_filter.1 hQ).2,
    fun P hP hl => ?_⟩
  let w := TotallyRealModularity.FormalGroupBadReduction.pv F P
  have hw : w.asIdeal = P.under (𝓞 F) := rfl
  have lw : (l : 𝓞 F) ∈ w.asIdeal := by
    rw [hw, Ideal.under, Ideal.mem_comap, map_natCast]; exact hl
  have ex : ∃ Q : Ideal Zb, Q.IsMaximal ∧ Q.under (𝓞 F) = w.asIdeal := ⟨P, hP, rfl⟩
  have cw : c w = ex.choose := dif_pos ex
  obtain ⟨m, e⟩ := ex.choose_spec
  have lQ : (l : Zb) ∈ ex.choose := by
    have : (l : 𝓞 F) ∈ ex.choose.under (𝓞 F) := by rw [e]; exact lw
    rwa [Ideal.under, Ideal.mem_comap, map_natCast] at this
  obtain ⟨g, hg, h⟩ := trans_primes F ex.choose P (by rw [e]; rfl)
  refine ⟨g, hg, ex.choose, Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨w, fin.mem_toFinset.2 ?_, cw⟩, m, lQ⟩, h⟩
  show w.asIdeal ∣ _
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact lw

theorem tau_good {N : ℕ} (N0 : 0 < N) (l : ℕ) [Fact l.Prime] {τ : Qb} (h1 : τ ^ N ≠ 1) : ∃ B : Finset ℕ,
    ∀ P : Ideal Zb, P.IsMaximal → Off B P → (l : Zb) ∉ P ∧ (N : Zb) ∉ P ∧
      ∀ O, IsValuationRingOf O P → O.valuation τ ≤ 1 ∧ O.valuation (τ ^ N - 1) = 1 := by
  have al : IsAlgebraic ℤ τ := (IsFractionRing.isAlgebraic_iff ℤ ℚ Qb).2 (Algebra.IsAlgebraic.isAlgebraic τ)
  obtain ⟨d, d0, hd⟩ := al.exists_integral_multiple
  let n : Zb := ⟨d • τ, hd⟩
  have e : τ * ((d : Zb) : Qb) = n := by simp [n, mul_comm]
  have d1 : ((d : Zb) : Qb) ≠ 0 := by simpa using d0
  have ne : n ^ N - (d : Zb) ^ N ≠ 0 := fun z => h1 (by
    have : (n : Qb) ^ N = ((d : Zb) : Qb) ^ N := congrArg Subtype.val (sub_eq_zero.1 z)
    rw [← e, mul_pow] at this
    exact (mul_left_eq_self₀.1 this).resolve_right (pow_ne_zero _ d1))
  obtain ⟨B, hB⟩ := DworkFamily.ClearedFamilyPolarisation.exists_finset_notMem_maximal_of_ne_zero (y := (d : Zb) * (n ^ N - (d : Zb) ^ N) * ((l : Zb) * (N : Zb)))
    (mul_ne_zero (mul_ne_zero (by exact_mod_cast d0) ne)
      (mul_ne_zero (by exact_mod_cast (Fact.out : l.Prime).ne_zero) (by exact_mod_cast N0.ne')))
  refine ⟨B, fun P hP o => ?_⟩
  have := hB P hP o
  simp only [hP.isPrime.mul_mem_iff_mem_or_mem, not_or] at this
  refine ⟨this.2.1, this.2.2, fun O hO => ?_⟩
  have vd := EllipticTateModule.GoodReductionValuationRing.v1 hO this.1.1
  have vn := EllipticTateModule.GoodReductionValuationRing.v1 hO this.1.2
  have vn' : O.valuation (n : Qb) ≤ 1 := (O.valuation_le_one_iff _).2 (hO n).1
  have key : τ = n / ((d : Zb) : Qb) := by rw [← e]; field_simp
  constructor
  · rw [key, map_div₀, vd, div_one]; exact vn'
  · have : τ ^ N - 1 = ((n ^ N - (d : Zb) ^ N : Zb) : Qb) / ((d : Zb) : Qb) ^ N := by
      rw [key]; push_cast
      rw [eq_div_iff (pow_ne_zero _ d1), div_pow, sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ d1), one_mul]
    rw [this, map_div₀, vn, map_pow, vd, one_pow, div_one]

theorem near {O : ValuationSubring Qb} {a τ : Qb} {N : ℕ} (h : O.valuation (a - τ) < 1) (t1 : O.valuation τ ≤ 1)
    (t2 : O.valuation (τ ^ N - 1) = 1) : O.valuation a ≤ 1 ∧ O.valuation (a ^ N - 1) = 1 := by
  have a1 : O.valuation a ≤ 1 := by
    have := O.valuation.map_add (a - τ) τ
    rw [sub_add_cancel] at this
    exact this.trans (max_le h.le t1)
  refine ⟨a1, ?_⟩
  have s1 : O.valuation (∑ i ∈ Finset.range N, a ^ i * τ ^ (N - 1 - i)) ≤ 1 :=
    O.valuation.map_sum_le fun i _ => by
      rw [map_mul, map_pow, map_pow]; exact mul_le_one' (pow_le_one' a1 _) (pow_le_one' t1 _)
  have lt : O.valuation (a ^ N - τ ^ N) < 1 := by
    rw [← geom_sum₂_mul, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right s1 zero_le h
  have : a ^ N - 1 = (a ^ N - τ ^ N) + (τ ^ N - 1) := by ring
  rw [this, Valuation.map_add_eq_of_lt_right _ (lt.trans_eq t2.symm), t2]

theorem unr_near {N l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : DworkFamily.Jac l j} (F : TotallyRealModularity.D.RankTwoDworkFamily N l j J) {K : Fld} {a : Qb}
    (fK : FiniteDimensional ℚ K) (hK : DworkFamily.K0 N 2 (N - 1) ≤ K) (ha : a ∈ K) {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (hN : (N : Zb) ∉ P) {O : ValuationSubring Qb} (hO : IsValuationRingOf O P) (v1 : O.valuation a ≤ 1)
    (v2 : O.valuation (a ^ N - 1) = 1) : Unram K P (TotallyRealModularity.D.WeightZeroOneTwistedFibre F a) := by
  have : NumberField K := ⟨⟩
  obtain ⟨n, ⟨d, hd⟩, e⟩ := (TotallyRealModularity.FormalGroupBadReduction.pv K P).exists_primeCompl_mul_eq_of_integer (⟨a, ha⟩ : K)
    ((TotallyRealModularity.FormalGroupBadReduction.comap_valuation_isEquiv_pv K hO).le_one_iff_le_one.1 v1)
  have e' : a * (algebraMap (𝓞 K) Zb d : Zb) = (algebraMap (𝓞 K) Zb n : Zb) := congrArg Subtype.val e
  have hd' : algebraMap (𝓞 K) Zb d ∉ P := hd
  refine TotallyRealModularity.D.o.unr_of F fK hK ha hP hl hN (d := algebraMap (𝓞 K) Zb d) (d : K).2 e' hd' fun c => ?_
  have lt := (hO _).2.1 c
  have vd := EllipticTateModule.GoodReductionValuationRing.v1 hO hd'
  generalize algebraMap (𝓞 K) Zb n = x at e' lt
  generalize algebraMap (𝓞 K) Zb d = y at e' lt vd
  have : ((x ^ N - y ^ N : Zb) : Qb) = (y : Qb) ^ N * (a ^ N - 1) := by
    have e2 : (x : Qb) = a * y := e'.symm
    rw [show ((x ^ N - y ^ N : Zb) : Qb) = (x : Qb) ^ N - (y : Qb) ^ N by norm_cast, e2]; ring
  rw [this, map_mul, map_pow, vd, one_pow, one_mul, v2] at lt
  exact lt_irrefl _ lt

theorem val_tr {F : Fld} {P : Ideal Zb} {a t : Qb} (ht : t ∈ F)
    (lo : ∀ g ∈ Gal F, ∀ O, IsValuationRingOf O P → O.valuation (g a - t) < 1) {h : G} (hh : h ∈ Gal F)
    {O : ValuationSubring Qb} (hO : IsValuationRingOf O (h • P)) : O.valuation (a - t) < 1 := by
  have c := MoretBaillyTheory.AbsoluteGaloisTransfer.centre_comap_smul hO h⁻¹
  rw [inv_smul_smul] at c
  have := lo _ (inv_mem hh) _ c
  rw [MoretBaillyTheory.AbsoluteGaloisTransfer.cm_lt] at this
  have e : MoretBaillyTheory.AbsoluteGaloisTransfer.ti h⁻¹ (h⁻¹ a - t) = a - t := by
    show ((h⁻¹)⁻¹ : G) (h⁻¹ a - t) = a - t
    rw [inv_inv, map_sub, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, mem_Gal.1 hh t ht]
  rwa [e] at this

theorem frob_red {F Nb : Fld} [NumberField F] [FiniteDimensional ℚ Nb] (le : F ≤ Nb) {P : Ideal Zb} [P.IsMaximal]
    {φ σ₁ σ : G} (hφ : IsFrob F P φ) (hI : Ine P ≤ Gal Nb) (h1 : φ⁻¹ * σ₁ ∈ Gal Nb) (s1 : σ₁ ∈ Gal F)
    (hσ : σ ∈ loc F P) : ∃ j : ℕ, ∀ {M : Type} [Group M] (r : G → M), IsHom (Gal F) r →
      (∀ g ∈ Gal F, g ∈ Gal Nb → r g = 1) → r σ = r σ₁ ^ j := by
  obtain ⟨j, i, hi, n, hn, e⟩ := CharactersWithLocalConditions.cyc Nb le hφ hσ.2 hσ.1
  refine ⟨j, fun r hr k => ?_⟩
  have φF : φ ∈ Gal F := hφ.1
  have nF : n ∈ Gal F := by
    have : n = (φ ^ j * i)⁻¹ * σ := by rw [e]; group
    rw [this]; exact mul_mem (inv_mem (mul_mem (pow_mem φF _) hi.2)) hσ.2
  have m1 : φ⁻¹ * σ₁ ∈ Gal F := mul_mem (inv_mem φF) s1
  have r1 : r σ₁ = r φ := by
    have : σ₁ = φ * (φ⁻¹ * σ₁) := by group
    rw [this, hr _ φF _ m1, k _ m1 h1, mul_one]
  rw [e, hr _ (mul_mem (pow_mem φF _) hi.2) _ nF, hr _ (pow_mem φF _) _ hi.2, k _ hi.2 (hI hi.1), k _ nF hn,
    hr.pow φF, r1, mul_one, mul_one]

theorem prim (X : Fld) [FiniteDimensional ℚ X] : ∃ θ ∈ X, ∀ g : G, g θ = θ → g ∈ Gal X := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ X
  refine ⟨α, α.2, fun g hg => ?_⟩
  have le : X ≤ IntermediateField.adjoin ℚ {(α : Qb)} := fun x hx => by
    have := IntermediateField.adjoin_map ℚ {α} X.val
    rw [Set.image_singleton] at this
    show x ∈ IntermediateField.adjoin ℚ {X.val α}
    rw [← this]
    exact (IntermediateField.mem_map _).2 ⟨⟨x, hx⟩, (congrArg (fun S => (⟨x, hx⟩ : X) ∈ S) hα).mpr trivial, rfl⟩
  exact CharactersWithLocalConditions.Gal_anti le (CharactersWithLocalConditions.mem_Gal_adjoin.2 hg)

def rootSetSubMulAction (f : ℚ[X]) : SubMulAction G Qb where
  carrier := f.rootSet Qb
  smul_mem' g z hz := by
    rw [Polynomial.mem_rootSet] at hz ⊢
    exact ⟨hz.1, by rw [AlgEquiv.smul_def, ← AlgEquiv.coe_toAlgHom, Polynomial.aeval_algHom_apply, hz.2, map_zero]⟩

instance (f : ℚ[X]) : Finite (rootSetSubMulAction f) := (Polynomial.rootSet_finite f Qb).to_subtype

end TotallyRealModularity.PlaceOrbitRepresentatives₂.A
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄ IsValuationRingOf)
open DworkFamily (Par₂ Jac Fam K0 ScalesParameterByRootOfUnity Geo Over kc tt Kb rd)
open DworkFamily.M (HasFrobeniusFixedEntries om rs)
open DworkFamily.R (Sg FunctionFieldGaloisGroup MemPlaceDecompositionGroup)
noncomputable section
set_option maxHeartbeats 400000
set_option linter.style.haveILetI false
namespace TotallyRealModularity.PlaceOrbitRepresentatives₂.B
open TotallyRealModularity.D.c TotallyRealModularity.PlaceOrbitRepresentatives₂.A
variable {l : ℕ} [Fact l.Prime] {F : Fld}

theorem st_pow {a : Qb} {pl : MoretBaillyTheory.PlaceOverPoint₂ a} {h : FunctionFieldGaloisGroup F} (hs : MemPlaceDecompositionGroup pl h) : ∀ j : ℕ, MemPlaceDecompositionGroup pl (h ^ j)
  | 0 => by intro z; exact Iff.rfl
  | j + 1 => by
    intro z
    rw [pow_succ]
    exact (st_pow hs j (h.1 z)).trans (hs z)

theorem fix_pow {Γ Y : Type} [Group Γ] [MulAction Γ Y] {γ : Γ} {y : Y} (h : γ • y = y) : ∀ j : ℕ, γ ^ j • y = y
  | 0 => by simp
  | j + 1 => by rw [pow_succ, mul_smul, h, fix_pow h j]

theorem main₂ (mb : MoretBaillyTheory.MoretBaillyTotallyReal) (hi : DworkFamily.F.HilbertIrreducibilityGaloisForm₂) (ch : ChebotarevDegreeOne₂) {p N : ℕ} [Fact p.Prime] (p2 : p ≠ 2) (N0 : N ≠ 0)
    (tF : TR F) (S : Sg F) {K : Subfield (kl p)} {K' : Subfield (kl l)} [Finite K] [Finite K'] (lt : Nat.card K ^ 2 < l)
    {V : Qb → Rep 2 (kl p)} {V' : Qb → Rep 2 (kl l)} {A A'} (s : Side S N K V A) (s' : Side S N K' V' A')
    {T : Rep 2 (kl p)} (t : TotallyRealModularity.D.c.IsRationalInverseCyclotomicDetRep F K T) (h0 : IsHom (Gal F) (V 0)) (h0' : IsHom (Gal F) (V' 0)) (sm : LocalLiftingRing.Sm (Gal F) (V' 0))
    (hV : ∀ τ ∈ F, τ ^ N ≠ 1 → IsHom (Gal F) (V τ) ∧ LocalLiftingRing.Sm (Gal F) (V τ) ∧ IsHom (Gal F) (V' τ) ∧ LocalLiftingRing.Sm (Gal F) (V' τ))
    (X : Fld) [FiniteDimensional ℚ X] (B₀ : Finset ℕ) (R : Finset (Ideal Zb))
    (hR : ∀ P ∈ R, P.IsMaximal ∧ (l : Zb) ∈ P ∧ ∀ σ ∈ loc F P, T σ = 1 ∧ V 0 σ = 1) :
    ∃ (F' : Fld) (a : Qb), GalOver F F' ∧ TR F' ∧ a ∈ F' ∧ a ^ N ≠ 1 ∧ Iso (Gal F') T (V a) ∧
      Iso (Gal F') (V' 0) (V' a) ∧
      (∀ P ∈ R, ∀ g ∈ Gal F, loc F (g • P) ≤ Gal F' ∧ ∀ O, IsValuationRingOf O (g • P) → O.valuation a < 1) ∧
      ∀ g ∈ Gal F, ∃ (P : Ideal Zb) (φ : G), P.IsMaximal ∧ Off B₀ P ∧ IsFrob F P φ ∧ φ⁻¹ * g ∈ Gal X ∧
        ∀ s ∈ Gal F, Dec (s • P) ≤ Gal F' ∧ (l : Zb) ∉ s • P ∧ (N : Zb) ∉ s • P ∧
          ∃ O, IsValuationRingOf O (s • P) ∧ O.valuation a ≤ 1 ∧ O.valuation (a ^ N - 1) = 1 := by
  haveI := tF.1
  haveI := CharactersWithLocalConditions.nf F
  obtain ⟨p0⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 (algebraMap F Qb 0)
  have z0 : algebraMap F Qb 0 = 0 := map_zero _
  have n0 : algebraMap F Qb 0 ^ N ≠ 1 := by simp [N0]
  have lift : ∀ σ ∈ Gal F, ∃ h, MemPlaceDecompositionGroup p0 h ∧ S.σ h = σ := fun σ hσ => S.lift _ p0 σ hσ (by simp)
  obtain ⟨X0, hX⟩ := s.spc _ p0 F n0 tF.1 le_rfl (0 : F).2
  obtain ⟨X', hX'⟩ := s'.spc _ p0 F n0 tF.1 le_rfl (0 : F).2
  have hA : ∀ h, MemPlaceDecompositionGroup p0 h → A h = X0 * V 0 (S.σ h) * X0⁻¹ := fun h hs => by rw [hX h hs (S.mem h), z0]
  have hA' : ∀ h, MemPlaceDecompositionGroup p0 h → A' h = X' * V' 0 (S.σ h) * X'⁻¹ := fun h hs => by rw [hX' h hs (S.mem h), z0]
  have t' : TotallyRealModularity.D.c.IsRationalInverseCyclotomicDetRep F K' fun g => X' * V' 0 g * X'⁻¹ := by
    refine ⟨hom_conj h0' _, levelCoprimality_conj sm _, fun g hg => ?_, fun g hg => ?_⟩ <;> obtain ⟨h, hs, rfl⟩ := lift g hg
    exacts [hA' h hs ▸ s'.rat h, hA' h hs ▸ s'.det h]
  obtain ⟨φ, hφ⟩ := ex_act A (TotallyRealModularity.D.c.tg S t.hom) s.rat (fun h => t.rat _ (S.mem h)) (det_eq s t)
    A' (TotallyRealModularity.D.c.tg S t'.hom) s'.rat (fun h => t'.rat _ (S.mem h)) (det_eq s' t')
  have triv : ∀ h, A h = 1 → A' h = 1 → TotallyRealModularity.D.c.tg S t.hom h = 1 → TotallyRealModularity.D.c.tg S t'.hom h = 1 → φ h = 1 := fun h a b c d =>
    Equiv.ext fun x => (hφ h x x).2 (by simp [a, b, c, d])
  have g1 : ∀ h, S.σ h = 1 → TotallyRealModularity.D.c.tg S t.hom h = 1 ∧ TotallyRealModularity.D.c.tg S t'.hom h = 1 := fun h e =>
    ⟨(congrArg T e).trans (AutomorphyLiftingStatement.IsHom.one t.hom), (congrArg (fun g => X' * V' 0 g * X'⁻¹) e).trans (AutomorphyLiftingStatement.IsHom.one t'.hom)⟩
  have ref : ∀ c, (c = 1 ∨ IsComplexConjugation₄ c) → ∀ Hs : Set G, (∀ σ ∈ Hs, (T σ = 1 ∧ V 0 σ = 1) ∨ (T σ = T c ∧ V 0 σ = V 0 c)) →
      ∃ x : SLTwoOverSubfield K × SLTwoOverSubfield K', MoretBaillyTheory.ReferencePoint φ (Polynomial.X ^ N - 1 : F[X]) Hs 0 p0 x := by
    intro c hc Hs hH
    obtain ⟨x, hx, ex⟩ : ∃ x ∈ SLTwoOverSubfield K, X0 * V 0 c * X0⁻¹ * x * (T c)⁻¹ = x := by
      rcases hc with rfl | hc
      · exact ⟨1, one_mem _, by simp [AutomorphyLiftingStatement.IsHom.one t.hom, AutomorphyLiftingStatement.IsHom.one h0]⟩
      have cF := EllipticTateModule.ComplexConjugationCMFields.complexConjugation_mem_gal_of_totallyReal tF hc
      have cc := MoretBaillyTheory.WeierstrassNormalFormTorsion.cc_sq hc
      obtain ⟨h, hs, rfl⟩ := lift c cF
      have d := t.det _ cF
      have d' := s.det h
      rw [coe_wc_eq_neg_one_of_Cc hc] at d d'
      refine hA h hs ▸ inv_conj (fun e => p2 ?_) (s.rat h) (t.rat _ cF) ?_ ?_ (by linear_combination -d')
        (by linear_combination -d)
      · exact (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
          ((CharP.cast_eq_zero_iff (kl p) p 2).1 (by exact_mod_cast e))
      · rw [hA h hs, ← hom_conj h0 X0 _ cF _ cF, cc]
        exact AutomorphyLiftingStatement.IsHom.one (hom_conj h0 X0)
      · rw [← t.hom _ cF _ cF, cc, AutomorphyLiftingStatement.IsHom.one t.hom]
    refine ⟨(⟨x, hx⟩, 1), fun h d => ?_, fun σ hσ h d => (hφ _ _ _).2 ⟨?_, ?_⟩, by simp [N0]⟩
    · have e : S.σ h = 1 := AlgEquiv.ext (sigma_eq_of_decOn S d)
      refine triv h ?_ ?_ (g1 h e).1 (g1 h e).2
      · simp [hA h d.1, e, AutomorphyLiftingStatement.IsHom.one h0]
      · simp [hA' h d.1, e, AutomorphyLiftingStatement.IsHom.one h0']
    · have e : S.σ h = σ := AlgEquiv.ext (sigma_eq_of_decOn S d)
      show A h * x * (T (S.σ h))⁻¹ = x
      rw [hA h d.1, e]
      rcases hH σ hσ with ⟨a, b⟩ | ⟨a, b⟩
      · simp [a, b]
      · rw [a, b, ex]
    · show A' h * 1 * (X' * V' 0 (S.σ h) * X'⁻¹)⁻¹ = 1
      rw [← hA' h d.1, mul_one, mul_inv_cancel]
  have opn : ∃ T₀ : Finset (MoretBaillyTheory.AlgClosureRatFunc Qb), ∀ h : FunctionFieldGaloisGroup F, (∀ z ∈ T₀, h.1 z = z) → φ h = 1 := by
    obtain ⟨T₁, h₁⟩ := s.opn
    obtain ⟨T₂, h₂⟩ := s'.opn
    obtain ⟨M₃, f₃, e₃⟩ := t.sm
    obtain ⟨M₄, f₄, e₄⟩ := t'.sm
    obtain ⟨T₃, h₃⟩ := exists_finset_fixing_imp_mem_Gal S M₃ f₃
    obtain ⟨T₄, h₄⟩ := exists_finset_fixing_imp_mem_Gal S M₄ f₄
    exact ⟨T₁ ∪ T₂ ∪ T₃ ∪ T₄, fun h hz => triv h (h₁ h fun z m => hz z (by simp [m])) (h₂ h fun z m => hz z (by simp [m]))
      (e₃ _ (S.mem h) (h₃ h fun z m => hz z (by simp [m]))) (e₄ _ (S.mem h) (h₄ h fun z m => hz z (by simp [m])))⟩
  have trans : ∀ x y : SLTwoOverSubfield K × SLTwoOverSubfield K', ∃ h : FunctionFieldGaloisGroup F, MoretBaillyTheory.Geo h.1 ∧ φ h • x = y := fun x y => by
    obtain ⟨h, hk, e, e'⟩ := goursat_SLTwoOverSubfield Fact.out (CharP.cast_eq_zero (kl l) l) lt S.σ.ker A A' (fun g _ => s.rat g)
      (fun g hg => ⟨s'.rat g, by simpa [show S.σ g = 1 from hg] using s'.det g⟩) s.sur s'.sur
      _ (mul_mem y.1.2 (inv_mem x.1.2)) _ (mul_mem y.2.2 (inv_mem x.2.2))
    exact ⟨h, (S.geo h).2 hk, (hφ _ _ _).2 (by simp [e, e', g1 h hk])⟩
  obtain ⟨θ, -, hθ⟩ := prim X
  have θR : θ ∈ rootSetSubMulAction (minpoly ℚ θ) :=
    Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral θ), minpoly.aeval ℚ θ⟩
  let rq : G →* Equiv.Perm (rootSetSubMulAction (minpoly ℚ θ)) := MulAction.toPermHom G (rootSetSubMulAction (minpoly ℚ θ))
  have rq_app : ∀ g : G, ((rq g ⟨θ, θR⟩ : rootSetSubMulAction (minpoly ℚ θ)) : Qb) = g θ := fun g => rfl
  let ψ : FunctionFieldGaloisGroup F →* Equiv.Perm (SLTwoOverSubfield K × SLTwoOverSubfield K') × Equiv.Perm (rootSetSubMulAction (minpoly ℚ θ)) := MonoidHom.prod φ (rq.comp S.σ)
  haveI : IsAlgClosure F Qb := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  have opnψ : ∃ T₀ : Finset (MoretBaillyTheory.AlgClosureRatFunc Qb), ∀ h : MoretBaillyTheory.ArithmeticGaloisGroup F Qb, (∀ z ∈ T₀, h.1 z = z) → ψ h = 1 := by
    obtain ⟨T₁, h₁⟩ := opn
    have fr := Polynomial.rootSet_finite (minpoly ℚ θ) Qb
    refine ⟨T₁ ∪ fr.toFinset.image kc, fun h hz => Prod.ext (h₁ h fun z m => hz z (by simp [m])) ?_⟩
    refine Equiv.ext fun w => Subtype.ext ?_
    show S.σ h (w : Qb) = w
    have m : (w : Qb) ∈ fr.toFinset := fr.mem_toFinset.2 w.2
    have e := S.act h w
    rw [hz _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, m, rfl⟩))] at e
    exact (TotallyRealModularity.D.c.kc_injective e).symm
  obtain ⟨τ, p, dτ, unrτ, sur⟩ := hi F Qb _ ψ opnψ (Polynomial.X ^ N - 1)
    (Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero N0) 1)
  have n1 : algebraMap F Qb τ ^ N ≠ 1 := fun e => dτ (by
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
    exact (algebraMap F Qb).injective (by rw [map_pow, e, map_one]))
  have τF : algebraMap F Qb τ ∈ F := τ.2
  obtain ⟨Xτ, hXτ⟩ := s.spc _ p F n1 tF.1 le_rfl τF
  obtain ⟨Xτ', hXτ'⟩ := s'.spc _ p F n1 tF.1 le_rfl τF
  obtain ⟨hv, ⟨M₁, f₁, e₁⟩, hv', ⟨M₂, f₂, e₂⟩⟩ := hV _ τF n1
  obtain ⟨M₃, f₃, e₃⟩ := t.sm
  obtain ⟨M₄, f₄, e₄⟩ := sm
  let Nb : Fld := F ⊔ X ⊔ M₁ ⊔ M₂ ⊔ M₃ ⊔ M₄
  haveI fN : FiniteDimensional ℚ Nb := fd_sup (fd_sup (fd_sup (fd_sup (fd_sup tF.1 inferInstance) f₁) f₂) f₃) f₄
  have gN : ∀ g ∈ Gal Nb, g ∈ Gal F ∧ g ∈ Gal X ∧ g ∈ Gal M₁ ∧ g ∈ Gal M₂ ∧ g ∈ Gal M₃ ∧ g ∈ Gal M₄ := fun g hg => by
    simp only [Nb, mem_Gal_sup] at hg
    exact ⟨hg.1.1.1.1.1, hg.1.1.1.1.2, hg.1.1.1.2, hg.1.1.2, hg.1.2, hg.2⟩
  have FN : F ≤ Nb := le_sup_left.trans (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
  have N0' : 0 < N := Nat.pos_of_ne_zero N0
  obtain ⟨Bτ, hBτ⟩ := tau_good N0' l n1
  have key : ∀ π : Equiv.Perm (rootSetSubMulAction (minpoly ℚ θ)), ∃ (P : Ideal Zb) (φP : G) (x : SLTwoOverSubfield K × SLTwoOverSubfield K'),
      (∃ g ∈ Gal F, rq g = π) → P.IsMaximal ∧ Off (B₀ ∪ Bτ) P ∧ Dec P ≤ Gal F ∧ IsFrob F P φP ∧
        (∀ g ∈ Gal F, rq g = π → φP⁻¹ * g ∈ Gal X) ∧ MoretBaillyTheory.ReferencePoint φ (Polynomial.X ^ N - 1 : F[X]) (loc F P) τ p x := by
    intro π
    by_cases hπ : ∃ g ∈ Gal F, rq g = π
    swap
    · exact ⟨⊥, 1, 1, fun h => (hπ h).elim⟩
    obtain ⟨g, hg, rfl⟩ := hπ
    obtain ⟨h₀, -, e₀⟩ := lift g hg
    obtain ⟨δ, gδ, eδ⟩ := trans (φ h₀ • 1) 1
    have sδ : S.σ δ = 1 := (S.geo δ).1 gδ
    obtain ⟨g₁, st₁, e₁'⟩ := sur (ψ (δ * h₀)) ⟨_, rfl⟩
    have eφ : φ g₁ = φ (δ * h₀) := congrArg Prod.fst e₁'
    have eR : rq (S.σ g₁) = rq g := by
      have := congrArg Prod.snd e₁'
      simpa [ψ, sδ, e₀] using this
    have fix₁ : φ g₁ • (1 : SLTwoOverSubfield K × SLTwoOverSubfield K') = 1 := by rw [eφ, map_mul, mul_smul, eδ]
    have σ₁F : S.σ g₁ ∈ Gal F := S.mem g₁
    obtain ⟨P, hP, oP, dP, iP, φP, fφ, nφ⟩ := ch F Nb FN fN (S.σ g₁) σ₁F (B₀ ∪ Bτ)
    haveI := hP
    refine ⟨P, φP, 1, fun _ => ⟨hP, oP, dP, fφ, fun g' hg' e' => ?_, fun h d => congrArg Prod.fst (unrτ h d),
      fun σ hσ g' d => ?_, dτ⟩⟩
    · have e1 : S.σ g₁ θ = g' θ := congrArg (fun q : Equiv.Perm (rootSetSubMulAction (minpoly ℚ θ)) =>
        ((q ⟨θ, θR⟩ : rootSetSubMulAction (minpoly ℚ θ)) : Qb)) (eR.trans e'.symm)
      have m : (S.σ g₁)⁻¹ * g' ∈ Gal X := hθ _ (by
        rw [AlgEquiv.mul_apply, ← e1, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply])
      have : φP⁻¹ * g' = (φP⁻¹ * S.σ g₁) * ((S.σ g₁)⁻¹ * g') := by group
      rw [this]
      exact mul_mem (gN _ nφ).2.1 m
    · obtain ⟨j, hj⟩ := frob_red FN fφ iP nφ σ₁F hσ
      have eσ : S.σ g' = σ := AlgEquiv.ext (sigma_eq_of_decOn S d)
      have sj : MemPlaceDecompositionGroup p (g₁ ^ j) := st_pow st₁ j
      have rA : V (algebraMap F Qb τ) σ = V (algebraMap F Qb τ) (S.σ (g₁ ^ j)) := by
        rw [map_pow]; exact (hj _ hv fun g hg m => e₁ g hg (gN g m).2.2.1).trans (AutomorphyLiftingStatement.IsHom.pow hv σ₁F j).symm
      have rA' : V' (algebraMap F Qb τ) σ = V' (algebraMap F Qb τ) (S.σ (g₁ ^ j)) := by
        rw [map_pow]; exact (hj _ hv' fun g hg m => e₂ g hg (gN g m).2.2.2.1).trans (AutomorphyLiftingStatement.IsHom.pow hv' σ₁F j).symm
      have rT : T σ = T (S.σ (g₁ ^ j)) := by
        rw [map_pow]; exact (hj _ t.hom fun g hg m => e₃ g hg (gN g m).2.2.2.2.1).trans (AutomorphyLiftingStatement.IsHom.pow t.hom σ₁F j).symm
      have rT' : X' * V' 0 σ * X'⁻¹ = X' * V' 0 (S.σ (g₁ ^ j)) * X'⁻¹ := by
        rw [map_pow]
        exact (hj _ t'.hom fun g hg m => by show X' * V' 0 g * X'⁻¹ = 1; rw [e₄ g hg (gN g m).2.2.2.2.2]; simp).trans
          (AutomorphyLiftingStatement.IsHom.pow t'.hom σ₁F j).symm
      have eA : A g' = A (g₁ ^ j) := by rw [hXτ g' d.1 (S.mem g'), hXτ _ sj (S.mem _), eσ, rA]
      have eA' : A' g' = A' (g₁ ^ j) := by rw [hXτ' g' d.1 (S.mem g'), hXτ' _ sj (S.mem _), eσ, rA']
      have eT : TotallyRealModularity.D.c.tg S t.hom g' = TotallyRealModularity.D.c.tg S t.hom (g₁ ^ j) := by
        show T (S.σ g') = T (S.σ (g₁ ^ j)); rw [eσ, rT]
      have eT' : TotallyRealModularity.D.c.tg S t'.hom g' = TotallyRealModularity.D.c.tg S t'.hom (g₁ ^ j) := by
        show X' * V' 0 (S.σ g') * X'⁻¹ = X' * V' 0 (S.σ (g₁ ^ j)) * X'⁻¹; rw [eσ, rT']
      have eq : φ g' = φ (g₁ ^ j) := Equiv.ext fun y =>
        ((hφ (g₁ ^ j) y (φ g' • y)).2 (by rw [← eA, ← eA', ← eT, ← eT']; exact (hφ g' y _).1 rfl)).symm
      rw [eq, map_pow]
      exact fix_pow fix₁ j
  choose Pf φf xf hPf using key
  let Pm₂ : Set (Equiv.Perm (rootSetSubMulAction (minpoly ℚ θ))) := {π | ∃ g ∈ Gal F, rq g = π}
  let S₂ : Finset (Ideal Zb) := (Set.toFinite Pm₂).toFinset.image Pf
  have mS₂ : ∀ P ∈ S₂, ∃ π ∈ Pm₂, Pf π = P := fun P hP => by
    obtain ⟨π, hπ, e⟩ := Finset.mem_image.1 hP
    exact ⟨π, (Set.toFinite Pm₂).mem_toFinset.1 hπ, e⟩
  have lS₂ : ∀ P ∈ S₂, ∀ g : G, (l : Zb) ∉ g • P := fun P hP g => by
    obtain ⟨π, hπ, rfl⟩ := mS₂ P hP
    obtain ⟨m, o, -⟩ := hPf π hπ
    exact (hBτ _ (WeilDeligneTheory.smul_max m g) (off_smul (fun q hq => o q (Finset.mem_union_right _ hq)) g)).1
  have lR : ∀ P ∈ R, ∀ g : G, (l : Zb) ∈ g • P := fun P hP g => by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have e : g⁻¹ • (l : Zb) = l := Subtype.ext (by
      show (g⁻¹ : G) ((l : Zb) : Qb) = ((l : Zb) : Qb)
      simp)
    rw [e]; exact (hR P hP).2.1
  have ex : ∀ P : Ideal Zb, ∃ (u : F) (pp : MoretBaillyTheory.PlaceOverPoint₂ (algebraMap F Qb u)) (x : SLTwoOverSubfield K × SLTwoOverSubfield K'),
      P ∈ R ∪ S₂ → MoretBaillyTheory.ReferencePoint φ (Polynomial.X ^ N - 1 : F[X]) (loc F P) u pp x ∧ (P ∈ R → u = 0) ∧ (P ∈ S₂ → u = τ) := by
    intro P
    by_cases hP : P ∈ R
    · obtain ⟨x, hx⟩ := ref 1 (.inl rfl) _ fun σ hσ => .inl ((hR P hP).2.2 σ hσ)
      exact ⟨0, p0, x, fun _ => ⟨hx, fun _ => rfl, fun h2 => ((lS₂ P h2 1) (by simpa using (hR P hP).2.1)).elim⟩⟩
    by_cases h2 : P ∈ S₂
    · obtain ⟨π, hπ, rfl⟩ := mS₂ P h2
      exact ⟨τ, p, xf π, fun _ => ⟨(hPf π hπ).2.2.2.2.2, fun h => (hP h).elim, fun _ => rfl⟩⟩
    · exact ⟨0, p0, 1, fun m => ((Finset.mem_union.1 m).elim hP h2).elim⟩
  choose τf pf xr hx using ex
  have maxA : ∀ P ∈ R ∪ S₂, P.IsMaximal := fun P m => (Finset.mem_union.1 m).elim (fun h => (hR P h).1) fun h => by
    obtain ⟨π, hπ, rfl⟩ := mS₂ P h
    exact (hPf π hπ).1
  obtain ⟨R', sub, dis, cov⟩ := MoretBaillyTheory.WeierstrassNormalFormTorsion.reps F (R ∪ S₂)
  obtain ⟨F', a, pl, x, gal, tr, aF, ne, fix, lo⟩ := mb F tF R' (fun P hP => maxA P (sub hP)) dis _ _ φ
    (Polynomial.X ^ N - 1) opn trans τf (fun _ => 1) pf xr (fun P hP => ⟨one_ne_zero, (hx P (sub hP)).1⟩)
    (fun c hc => ⟨0, p0, ref c (.inr hc) {c} fun σ e => .inr (by rw [show σ = c from e]; exact ⟨rfl, rfl⟩)⟩)
  have aN : a ^ N ≠ 1 := fun e => ne (by simp [e])
  have fx : ∀ h, MemPlaceDecompositionGroup pl h → S.σ h ∈ Gal F' → φ h • x = x := fun h hs hg =>
    fix h ⟨hs, fun c hc => (S.act h c).trans (congrArg kc (mem_Gal.1 hg c hc))⟩
  have lo1 : ∀ P ∈ R', ∀ g ∈ Gal F, ∀ O, IsValuationRingOf O P → O.valuation (g a - (τf P : Qb)) < 1 := fun P hP g hg O hO => by
    have := ((lo P hP).1 g hg).2 O hO
    rwa [OneMemClass.coe_one, map_one] at this
  have at' : ∀ P ∈ R ∪ S₂, ∀ g ∈ Gal F, ∃ P' ∈ R', ∃ h ∈ Gal F, g • P = h • P' ∧ (P ∈ R → τf P' = 0) ∧
      (P ∈ S₂ → τf P' = τ) := fun P hP g hg => by
    obtain ⟨g', hg', P', hP', rfl⟩ := cov P hP
    refine ⟨P', hP', g * g', mul_mem hg hg', (mul_smul _ _ _).symm, fun h => (hx P' (sub hP')).2.1 ?_,
      fun h => (hx P' (sub hP')).2.2 ?_⟩
    · rcases Finset.mem_union.1 (sub hP') with m | m
      · exact m
      · exact ((lS₂ P' m g') (by simpa using lR _ h 1)).elim
    · rcases Finset.mem_union.1 (sub hP') with m | m
      · exact ((lS₂ _ h 1) (by simpa using lR P' m g')).elim
      · exact m
  refine ⟨F', a, gal, tr, aF, aN, iso_of s pl aN tr.1 gal.1 aF x.1 fun h hs hg => ((hφ _ _ _).1 (fx h hs hg)).1, ?_,
    fun P hP g hg => ?_, fun g hg => ?_⟩
  · obtain ⟨Y, hY⟩ := iso_of (T := fun g => X' * V' 0 g * X'⁻¹) s' pl aN tr.1 gal.1 aF x.2
      fun h hs hg => ((hφ _ _ _).1 (fx h hs hg)).2
    exact ⟨Y * X', fun g hg => by rw [hY g hg]; group⟩
  · obtain ⟨P', hP', h, hh, e, e0, -⟩ := at' P (Finset.mem_union_left _ hP) g hg
    rw [e]
    refine ⟨((lo P' hP').1 h hh).1, fun O hO => ?_⟩
    have := val_tr (τf P').2 (lo1 P' hP') hh hO
    rwa [e0 hP, ZeroMemClass.coe_zero, sub_zero] at this
  · have hπ : rq g ∈ Pm₂ := ⟨g, hg, rfl⟩
    have m2 : Pf (rq g) ∈ S₂ := Finset.mem_image.2 ⟨_, (Set.toFinite Pm₂).mem_toFinset.2 hπ, rfl⟩
    obtain ⟨hP, oP, dP, fφ, gX, -⟩ := hPf _ hπ
    refine ⟨Pf (rq g), φf (rq g), hP, fun q hq => oP q (Finset.mem_union_left _ hq), fφ, gX g hg rfl, fun s hs => ?_⟩
    obtain ⟨P', hP', h, hh, e, -, eτ⟩ := at' _ (Finset.mem_union_right _ m2) s hs
    have oB : Off Bτ (s • Pf (rq g)) := off_smul (fun q hq => oP q (Finset.mem_union_right _ hq)) s
    obtain ⟨hl, hN, hv⟩ := hBτ _ (WeilDeligneTheory.smul_max hP s) oB
    obtain ⟨O, hO⟩ := EllipticTateModule.GoodReductionValuationRing.exO (WeilDeligneTheory.smul_max hP s)
    have v := val_tr (τf P').2 (lo1 P' hP') hh (e ▸ hO)
    rw [eτ m2] at v
    refine ⟨fun y hy => ((lo P' hP').1 h hh).1 (by rw [← e]; exact ⟨hy, dec_smul dP hs hy⟩), hl, hN, O, hO,
      near v (hv O hO).1 (hv O hO).2⟩
end TotallyRealModularity.PlaceOrbitRepresentatives₂.B
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄ IsValuationRingOf)
noncomputable section
namespace TotallyRealModularity
open TotallyRealModularity.D TotallyRealModularity.D.c TotallyRealModularity.PlaceOrbitRepresentatives₂.A TotallyRealModularity.PlaceOrbitRepresentatives₂.B in
theorem curveFrobeniusGeneratingImplication_holds : TotallyRealModularity.ResiduallyIrreducible.CurveFrobeniusGeneratingImplication := by
  intro mb hi dv ch N p q l _ _ jp jl Jp Jl Fp Fl Yp Yl F X ρb Z B₀ hN p2 pN lN ⟨f, f0, hq⟩ lt mp ml tF hK fz hρ fX gX hl
  subst hq
  have := tF.1
  have := CharactersWithLocalConditions.nf F
  have := fX
  obtain ⟨Sσ⟩ := DworkFamily.R.sig F
  have N0 : N ≠ 0 := by have := hN.2; omega
  have n0 : (0 : Qb) ^ N ≠ 1 := by simp [N0]
  have l2 : l ≠ 2 := by
    have := Nat.one_lt_pow f0.ne' (Fact.out : p.Prime).one_lt
    nlinarith
  obtain ⟨A, s⟩ := side Sσ Fp hN hK mp
  obtain ⟨A', s'⟩ := side Sσ Fl hN hK (f := 1) (by rwa [pow_one])
  obtain ⟨fp, cp⟩ := finite_Fq_and_card_le_pow (k := kl p) (p := p) f0
  have fl := (finite_Fq_and_card_le_pow (k := kl l) (p := l) one_pos).1
  have rp := (dv N p _ jp Jp Fp Yp F 0 hN p2 mp tF hK (zero_mem _) n0 pN).1
  have rl := (dv N l _ jl Jl Fl Yl F 0 hN l2 ml tF hK (zero_mem _) n0 lN).1
  have t : c.IsRationalInverseCyclotomicDetRep F (IterateFrobeniusFixedField (kl p) p f) fun g => Z⁻¹ * ρb g * Z⁻¹⁻¹ := by
    refine ⟨hom_conj fz.1 _, levelCoprimality_conj (fz.2.imp fun _ h => ⟨h.1, fun g a b => h.2 g ⟨a, b⟩⟩) _, fun g hg => ?_,
      fun g hg => ?_⟩
    · exact (hρ g hg).1
    · rw [Units.val_mul, Units.val_mul, Matrix.det_units_conj, coe_wc_eq_ek, (hρ g hg).2]
  obtain ⟨R, hR, cov⟩ := exists_finset_places_over_orbit_representatives F l
  obtain ⟨F', a, h1, h2, h3, h4, ⟨Y, hY⟩, h6, h7, h8⟩ := main₂ mb hi ch p2 N0 tF Sσ
    ((Nat.pow_le_pow_left cp 2).trans_lt lt) s s' t (AutomorphyLiftingStatement.IsHom.red rp.1) (AutomorphyLiftingStatement.IsHom.red rl.1) (PolarisedDeformation.th2.sm_red_of_isRep rl)
    (fun τ hτ n1 => by
      have dp := (dv N p _ jp Jp Fp Yp F τ hN p2 mp tF hK hτ n1 pN).1
      have dl := (dv N l _ jl Jl Fl Yl F τ hN l2 ml tF hK hτ n1 lN).1
      exact ⟨AutomorphyLiftingStatement.IsHom.red dp.1, PolarisedDeformation.th2.sm_red_of_isRep dp, AutomorphyLiftingStatement.IsHom.red dl.1, PolarisedDeformation.th2.sm_red_of_isRep dl⟩)
    X B₀ R fun P hP => ⟨(hR P hP).1, (hR P hP).2, fun σ hσ => by
      obtain ⟨e1, e2⟩ := hl P (hR P hP).1 (hR P hP).2 σ hσ
      exact ⟨by show Z⁻¹ * ρb σ * Z⁻¹⁻¹ = 1; simp [e1], e2⟩⟩
  refine ⟨F', a, h1, h2, h3, h4, ⟨Y * Z⁻¹, fun g hg => by rw [hY g hg]; group⟩, h6, fun P hP hlP => ?_,
    fun g hg => ?_⟩
  · obtain ⟨g, hg, Q, hQ, rfl⟩ := cov P hP hlP
    exact h7 Q hQ g hg
  · obtain ⟨P, φ, hP, oP, fφ, gφ, hs⟩ := h8 g hg
    refine ⟨P, φ, hP, oP, fφ, gφ, fun s₀ hs₀ => ?_⟩
    obtain ⟨dP, hl', hN', O, hO, v1, v2⟩ := hs s₀ hs₀
    exact ⟨dP, unr_near Fl h2.1 (hK.trans h1.1) h3 (WeilDeligneTheory.smul_max hP s₀) hl' hN' hO v1 v2⟩
end TotallyRealModularity
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke IsGaloisCharacterOfHecke)
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄)
open DworkFamily.CharacterTwistImage (residueUnit₃ teichmullerUnitLift)
noncomputable section
namespace TotallyRealModularity.ResidualReductionLemmas.ResidualTwistLift
open G Pg ResidualDeterminantField
variable {l : ℕ} [Fact l.Prime]
theorem fz_of_rep {H : Subgroup G} {R : Rep 2 (Ol l)} (h : IsRep H R) : IsOpenKernelHom H (red R) := by
  obtain ⟨Z, fZ, k⟩ := GaloisComparison.loc_ker h
  exact ⟨fun a ha b hb => by simp only [red, h.1 a ha b hb, map_mul], Z, fZ, fun g hg => k g hg.1 hg.2⟩
theorem odd_red {w : ℤ} {h : HodgeTateWeightFamily l} {F : Fld} {R : Rep 2 (Ol l)} (t : PotCrystallineRegularWeightRep w h F R) (c : G) (hc : IsComplexConjugation₄ c) :
    (red R c).val.det = -1 := by
  have d2 : (red R c).val.det = residue (Ol l) (R c).val.det := (RingHom.map_det (residue (Ol l)) _).symm
  have e : (R c).val.det = -1 := Subtype.ext (by
    have := det_val R c
    rw [t.odd c hc] at this
    simpa using this)
  rw [d2, e, map_neg, map_one]
theorem coe_ru9_epsO_mul_det_eq_ek_mul_det_red (R : Rep 2 (Ol l)) (g : G) :
    ((residueUnit₃ l (WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g * Matrix.GeneralLinearGroup.det (R g)) : (kl l)ˣ) : kl l) = ek l g * (red R g).val.det := by
  obtain ⟨e, h1, h2⟩ := eps_res (l := l) g
  have k : ek l g = residue (Ol l) e := by
    rw [h2, ek, ZMod.natCast_val]
    rfl
  have d2 : (red R g).val.det = residue (Ol l) (R g).val.det := (RingHom.map_det (residue (Ol l)) _).symm
  have e1 : ((WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g : (Ol l)ˣ) : Ol l) = e := Subtype.ext (by rw [WeilDeligneTheory.A.coe_integralCyclotomicCharacter, h1])
  rw [map_mul, Units.val_mul]
  show residue (Ol l) ((WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g : (Ol l)ˣ) : Ol l) * residue (Ol l) (R g).val.det = _
  rw [e1, ← k, ← d2]
theorem residueUnit_dl_mul_ek_mul_det (R : Rep 2 (Ol l)) (g : G) : ((residueUnit₃ l (dl R g) : (kl l)ˣ) : kl l) * (ek l g * (red R g).val.det) = 1 := by
  rw [← coe_ru9_epsO_mul_det_eq_ek_mul_det_red, dl, map_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
theorem tw_tw {n : ℕ} {A : Type} [CommRing A] (ρ : Rep n A) (a b : G → Aˣ) :
    TensorProductLifting.tw (TensorProductLifting.tw ρ a) b = TensorProductLifting.tw ρ fun g => a g * b g :=
  funext fun g => Units.ext (by rw [AutomorphicRepresentationsGL.tw_val, AutomorphicRepresentationsGL.tw_val, AutomorphicRepresentationsGL.tw_val, smul_smul, Units.val_mul, mul_comm])
theorem lift_p (hAt : AutomorphyLifting.E.At) (hT : ThX) {w : ℤ} {h : HodgeTateWeightFamily l} {F B L : Fld} [NumberField L] [IsCMField L] (ι : Ql l ≃+* ℂ)
    {R : Rep 2 (Ol l)} (tF : TR F) (t : PotCrystallineRegularWeightRep w h F R) (fz : IsHom (Gal F) (red R)) (tB : TR B) (hFB : F ≤ B) (hBL : B ≤ L)
    {ψ : G → (kl l)ˣ} (fψ : IsOpenKernelHom (Gal B) ψ) (hd : ∀ g ∈ Gal B, ek l g * (TensorProductLifting.tw (red R) ψ g).val.det = 1)
    (big : Big L (red R)) (ra : IsResiduallyAutomorphicOverCM ι L (TensorProductLifting.tw (red R) ψ))
    (Qf : Rep 2 (Ol l) → Prop) (hQ : ∀ θ : G → (Ol l)ˣ, AutomorphyLifting.HasFiniteInertiaImageAwayFromEll L (c1 θ) → Qf (TensorProductLifting.tw R θ))
    (hl : ∀ (π : Cusp L (Fin 2)) (r R' : Rep 2 (Ol l)) (h' : HodgeTateWeightFamily l), IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → IsAttachedHalfExponent π ι (hf 2) r → AutomorphyLifting.IsPolarisedLift L R' r → Qf R' →
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ L P R' ∧ PadicHodge.D.dR 2 l L P R' h' ∧ Regular 2 P h') →
      ∃ π₁ : Cusp L (Fin 2), IsUnitaryConjSelfDual π₁ ∧ π₁.IsRegularAlgebraic ∧ AutomorphyLifting.E.InfinityTypeMatchesHodgeTate ι π₁ h' ∧ IsAttachedHalfExponent π₁ ι (hf 2) R') :
    ∃ π : Cusp L (Fin 2), IsAttachedUnitaryOfWeight ι w h R π := by
  obtain ⟨π, r, cs, rA, at', iso⟩ := ra
  have hFL := hFB.trans hBL
  have fL : FiniteDimensional ℚ L := inferInstance
  have rL := t.rep.mono (Gal_anti hFL)
  obtain ⟨n, n0, hn⟩ := t.det
  obtain ⟨θ, η, m, uη, aη, hs, fθ, iη, pθ⟩ := hT l w F L ι (dl R) tF hFL (WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 (isCharacter_invCyclotomicDet t.rep))
    (fun c hc => Units.ext (Subtype.ext (by
      show ((dl R c : Ol l) : Ql l) = 1
      rw [coe_invCyclotomicDet_eq, AutomorphicRepresentationsGL.La.cyclotomic_complexConjugation hc, t.odd c hc]
      norm_num))) ⟨n, n0, fun g hg => by
      have e0 : eps l g ≠ 0 := AutomorphicRepresentationsGL.eps_ne g
      have d0 : (gen R g).val.det ≠ 0 := (Matrix.isUnits_det_units (gen R g)).ne_zero
      have e : (eps l g * (gen R g).val.det)⁻¹ * eps l g ^ (1 - w) = ((gen R g).val.det * eps l g ^ w)⁻¹ := by
        rw [zpow_sub₀ e0, zpow_one]
        field_simp
      rw [coe_invCyclotomicDet_eq, e, inv_pow, hn g hg, inv_one]⟩
  have rθ : IsRep (Gal L) (c1 θ) := aη.1
  have chθ := WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.1 rθ
  obtain ⟨N₁, f₁, h₁⟩ := hf.exists_finite_field_ru_eq_one fL rθ
  obtain ⟨N₂, f₂, h₂⟩ := fψ.2
  have sθ : Sm (Gal L) (fun g => residueUnit₃ l (θ g)) := ⟨N₁, f₁, fun g _ m => (h₁ g m).2⟩
  have hBL' := Gal_anti hBL
  let ξ : G → (kl l)ˣ := fun g => residueUnit₃ l (θ g) * (ψ g)⁻¹
  have hξ : IsHom (Gal L) ξ := fun a ha b hb => by
    simp only [ξ, chθ.1 a ha b hb, map_mul, fψ.1 a (hBL' ha) b (hBL' hb), mul_inv]
    exact mul_mul_mul_comm _ _ _ _
  let ξ₀ : G → (Ol l)ˣ := fun g => teichmullerUnitLift l (ξ g)
  have h0 : IsHom (Gal L) ξ₀ := fun a ha b hb => by simp only [ξ₀, hξ a ha b hb, map_mul]
  have s0 : Sm (Gal L) ξ₀ := ⟨N₁ ⊔ N₂, inferInstance, fun g hg m => by
    obtain ⟨m1, m2⟩ := mem_Gal_sup.1 m
    show teichmullerUnitLift l (residueUnit₃ l (θ g) * (ψ g)⁻¹) = 1
    rw [show residueUnit₃ l (θ g) = 1 from (h₁ g m1).2, h₂ g ⟨hBL' hg, m2⟩, inv_one, mul_one, map_one]⟩
  have r₀ : IsRep (Gal L) (c1 ξ₀) := WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 (DworkFamily.CharacterTwistImage.isCh_of_isHom_of_sm h0 s0)
  have hp : ∀ c, GreenbergWilesCohomology.Conj c → ∀ g ∈ Gal L, ξ₀ g * ξ₀ (c * g * c⁻¹) = 1 := fun c hc g hg => by
    have cB : c ∈ Gal B := Gal_anti (hf.totallyReal_le_maximalRealSubfield tB hBL) (kb.conj_mem hc)
    have gB := hBL' hg
    have pc : ψ (c * g * c⁻¹) = ψ g := by
      rw [fψ.1 _ (mul_mem cB gB) _ (inv_mem cB), fψ.1 _ cB _ gB, LocalLiftingRing.IsHom.inv fψ.1 cB]
      exact mul_inv_cancel_comm _ _
    have key : ξ g * ξ (c * g * c⁻¹) = 1 := by
      refine Units.ext ?_
      have d := hd g gB
      have u := residueUnit_dl_mul_ek_mul_det R g
      have e1 := congrArg (fun x : (kl l)ˣ => (x : kl l))
        (show residueUnit₃ l (θ g) * residueUnit₃ l (θ (c * g * c⁻¹)) = residueUnit₃ l (dl R g) by
          rw [← map_mul, hs c (kb.conj_mem hc) (quotientKrullDim.complexConj_not_mem_gal₄ hc) g hg])
      rw [AutomorphicRepresentationsGL.tw_val, Matrix.det_smul] at d
      simp only [Units.val_mul, Fintype.card_fin] at e1 d
      simp only [ξ, pc, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_one]
      have p0 : ((ψ g : (kl l)ˣ) : kl l) ≠ 0 := Units.ne_zero _
      have ab : ((residueUnit₃ l (θ g) : (kl l)ˣ) : kl l) * ((residueUnit₃ l (θ (c * g * c⁻¹)) : (kl l)ˣ) : kl l) =
          ((ψ g : (kl l)ˣ) : kl l) ^ 2 := by
        linear_combination e1 - ((residueUnit₃ l (dl R g) : (kl l)ˣ) : kl l) * d + ((ψ g : (kl l)ˣ) : kl l) ^ 2 * u
      field_simp
      linear_combination ab
    show teichmullerUnitLift l (ξ g) * teichmullerUnitLift l (ξ (c * g * c⁻¹)) = 1
    rw [← map_mul, key, map_one]
  obtain ⟨π', c', ra', a'⟩ := res_tw hAt ι cs rA at' r₀ s0 hp
  have iso' : Iso (Gal L) (red (TensorProductLifting.tw R θ)) (red (TensorProductLifting.tw r ξ₀)) := by
    have e : (fun g => residueUnit₃ l (ξ₀ g)) = ξ := funext fun g => DworkFamily.CharacterTwistImage.residueUnit_teichmullerUnitLift _
    have e2 : TensorProductLifting.tw (red R) (fun g => residueUnit₃ l (θ g)) = TensorProductLifting.tw (TensorProductLifting.tw (red R) ψ) ξ := by
      rw [tw_tw]
      exact congrArg _ (funext fun g => (mul_inv_cancel_comm_assoc (ψ g) _).symm)
    rw [DworkFamily.CharacterTwistImage.red_tw, DworkFamily.CharacterTwistImage.red_tw, e, e2]
    exact DworkFamily.CharacterTwistImage.iso_tw _ iso
  have big' : Big L (red (TensorProductLifting.tw R θ)) := by
    rw [DworkFamily.CharacterTwistImage.red_tw]
    exact DworkFamily.F.big_image_twist_stable l 2 L (red R) _ (fun a ha b hb => fz a (Gal_anti hFL ha.1) b (Gal_anti hFL hb.1))
      (fun a ha b hb => by simp only [chθ.1 a ha b hb, map_mul]) sθ big
  have lf : AutomorphyLifting.IsPolarisedLift L (TensorProductLifting.tw R θ) (TensorProductLifting.tw r ξ₀) := ⟨AutomorphicRepresentationsGL.rep_tw rL chθ, pol_tw (hf.totallyReal_le_maximalRealSubfield tF hFL) hFL t.rep.1 chθ.1 hs,
    iso', ae_tw hFL t.ae aη, big'⟩
  obtain ⟨π₁, c₁, -, i₁, a₁⟩ := hl π' _ (TensorProductLifting.tw R θ) (fun j => multisetSumset (h j) {m j}) c' ra' a' lf (hQ θ fθ) fun P hP hl' =>
    have q := Pcr_and_dR_twist_sumM fL hFL t.rep rθ hP hl' (t.pcr P hP hl').1 (t.pcr P hP hl').2 (pθ P hP hl').1 (pθ P hP hl').2
    ⟨q.1, q.2, reg_sum t.hw m P⟩
  have ai : IsAttachedHalfExponent (η.pow (-1)).cusp ι (w - 1) (c1 fun g => (θ g)⁻¹) := by
    have := attached_character_inv aη
    rwa [neg_sub] at this
  have ap := ((hAt l 2 L ι π₁ (hf 2) (TensorProductLifting.tw R θ)).2 two_pos c₁.1 a₁).2.1 _ _ _ ai
  rw [DworkFamily.CharacterTwistImage.tw_inv, show hf 2 + (w - 1) = w by simp [hf]] at ap
  refine ⟨π₁.tw (η.pow (-1)), BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ _ (fun x => ?_) c₁.1, fun φ => ?_, ap⟩
  · have u := (AutomorphicRepresentationsGL.Hecke.unitary_iff η).1 uη x
    show ‖(((η.χ x ^ (-1 : ℤ) : ℂˣ)) : ℂ)‖ = 1
    simp [u]
  · have e : (π₁.tw (η.pow (-1))).tw η = π₁ := hv.tw_inv_tw π₁ η
    have q := da.inf_tw (π₁.tw (η.pow (-1))) η (rsC L φ)
    rw [e, i₁ φ, iη φ, multisetSum_singleton_eq_map_add] at q
    simp only [multisetSum_singleton_eq_map_add] at q
    refine Multiset.map_injective (add_left_injective (((1 - w : ℤ) : ℂ) / 2 - m (ι.symm.toRingHom.comp φ))) ?_
    refine q.symm.trans ?_
    rw [Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ => ?_
    simp only [Function.comp]
    push_cast
    ring
end TotallyRealModularity.ResidualReductionLemmas.ResidualTwistLift
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄)
noncomputable section
namespace TotallyRealModularity.ResidualReductionLemmas.LinearDisjointFontaineMazur
open G Pg ResidualDeterminantField ResidualTwistLift
variable {l : ℕ} [Fact l.Prime]
theorem disj_trans {F M L X Y : Fld} (d1 : LinearlyDisjointFromGalois F M X) (d2 : LinearlyDisjointFromGalois M L Y) (hY : Gal Y ≤ Gal X) : LinearlyDisjointFromGalois F L X :=
  fun g hg => by
    obtain ⟨h₁, m₁, e₁⟩ := d1 g hg
    obtain ⟨h₂, m₂, e₂⟩ := d2 h₁ m₁
    exact ⟨h₂, m₂, by simpa [mul_assoc] using mul_mem (hY e₂) e₁⟩
theorem disj_sup {B L₁ L₂ X Y : Fld} (hB : B ≤ L₁) (d : LinearlyDisjointFromGalois B L₂ Y) (h1 : Gal Y ≤ Gal L₁) (h2 : Gal Y ≤ Gal X) :
    LinearlyDisjointFromGalois L₁ (L₁ ⊔ L₂) X := fun g hg => by
  obtain ⟨h, hh, e⟩ := d g (Gal_anti hB hg)
  have : h ∈ Gal L₁ := by simpa using mul_mem hg (inv_mem (h1 e))
  exact ⟨h, mem_Gal_sup.2 ⟨this, hh⟩, h2 e⟩
theorem irr_disj {F L X : Fld} {ρ : Rep 2 (kl l)} (hFL : F ≤ L) (d : LinearlyDisjointFromGalois F L X) (hc : Gal X ≤ Gal (cyc l))
    (hk : ∀ g ∈ Gal F, g ∈ Gal X → ρ g = 1) (hm : IsHom (Gal F) ρ) (i : Irr (Gal F ⊓ Gal (cyc l)) ρ) :
    Irr (Gal L ⊓ Gal (cyc l)) ρ := fun V hV => i V fun g hg v hv => by
  have g1 : g ∈ Gal F := (Subgroup.mem_inf.1 hg).1
  have g2 : g ∈ Gal (cyc l) := (Subgroup.mem_inf.1 hg).2
  obtain ⟨h, hL, e⟩ := d g g1
  have hF := Gal_anti hFL hL
  have hgc : h ∈ Gal (cyc l) := by simpa using mul_mem g2 (inv_mem (hc e))
  have r : ρ g = ρ h := by
    rw [show g = h * (h⁻¹ * g) by group, hm _ hF _ (mul_mem (inv_mem hF) g1), hk _ (mul_mem (inv_mem hF) g1) e,
      mul_one]
  rw [r]
  exact hV h ⟨hL, hgc⟩ v hv
theorem idx_disj {F L X : Fld} (hFL : F ≤ L) (d : LinearlyDisjointFromGalois F L X) (hc : Gal X ≤ Gal (cyc l)) :
    (Gal (cyc l)).relIndex (Gal L) = (Gal (cyc l)).relIndex (Gal F) := by
  have e : Gal (cyc l) = (modCyclotomicCharacter l).ker := Subgroup.ext fun g => by rw [EllipticTateModule.BigImagePersistence.mem_cyc, MonoidHom.mem_ker]
  rw [e, Subgroup.relIndex_ker, Subgroup.relIndex_ker]
  refine congrArg _ (congrArg _ (le_antisymm (Subgroup.map_mono (Gal_anti hFL)) ?_))
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨h, hL, m⟩ := d x hx
  have k : modCyclotomicCharacter l (h⁻¹ * x) = 1 := EllipticTateModule.BigImagePersistence.mem_cyc.1 (hc m)
  refine ⟨h, hL, ?_⟩
  rw [map_mul, map_inv, inv_mul_eq_one] at k
  exact k
theorem core_i (hAt : AutomorphyLifting.E.At) (hT : ThX) (eg : DisjointCMDescentRegular) (su : SolubleDescentRegularWeight) (aq : ResiduallyIrreducible.IrreducibleImpliesAdequate) (be : ResiduallyIrreducible.BaseEx) (rp : ResiduallyIrreducible.ResidualPotentialAutomorphyDisjoint)
    {w : ℤ} {h : HodgeTateWeightFamily l} {F : Fld} [NumberField F] {ι : Ql l ≃+* ℂ} {R : Rep 2 (Ol l)} (l24 : 24 < l) (tF : TR F)
    (t : PotCrystallineRegularWeightRep w h F R) (irr : Irr (Gal F ⊓ Gal (cyc l)) (red R)) (Qf : Fld → Rep 2 (Ol l) → Prop)
    (hQ : ∀ (L : Fld) (θ : G → (Ol l)ˣ), F ≤ L → AutomorphyLifting.HasFiniteInertiaImageAwayFromEll L (c1 θ) → Qf L (TensorProductLifting.tw R θ))
    (Hl : ∀ (L : Fld) [NumberField L] [IsCMField L], (Gal (cyc l)).relIndex (Gal L) = (Gal (cyc l)).relIndex (Gal F) →
      ∀ (π : Cusp L (Fin 2)) (r R' : Rep 2 (Ol l)) (h' : HodgeTateWeightFamily l), IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → IsAttachedHalfExponent π ι (hf 2) r → AutomorphyLifting.IsPolarisedLift L R' r →
      Qf L R' → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ L P R' ∧ PadicHodge.D.dR 2 l L P R' h' ∧ Regular 2 P h') →
      ∃ π₁ : Cusp L (Fin 2), IsUnitaryConjSelfDual π₁ ∧ π₁.IsRegularAlgebraic ∧ AutomorphyLifting.E.InfinityTypeMatchesHodgeTate ι π₁ h' ∧ IsAttachedHalfExponent π₁ ι (hf 2) R') :
    ∃ π : Cusp F (Fin 2), IsAttachedUnitaryOfWeight ι w h R π := by
  have fF := tF.1
  have fz := fz_of_rep t.rep
  obtain ⟨M, fM, hM⟩ := fz.2
  obtain ⟨X, fX, leX, gX'⟩ := SolubleTowers.TwoCharacterSums.clo (F ⊔ M ⊔ cyc l) inferInstance
  have gX : GalOver F X := gX' F (le_sup_left.trans (le_sup_left.trans leX))
  have hXc : Gal X ≤ Gal (cyc l) := Gal_anti (le_sup_right.trans leX)
  have hXk : ∀ g ∈ Gal F, g ∈ Gal X → red R g = 1 := fun g hg m =>
    hM g ⟨hg, Gal_anti (le_sup_right.trans (le_sup_left.trans leX)) m⟩
  obtain ⟨B, ψ, N, f, sB, dB, fψ, base⟩ := be l F X (red R) (by omega) tF fX gX ⟨fz, odd_red t, irr⟩
  have tB := base.tr
  have fB := tB.1
  have : NumberField B := nf B
  have hFB := sB.1
  have gB : GalOver B B := ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
  have gX₁ : GalOver B (B ⊔ X) := go_sup gB fun g hg h hh => gX.2 g (Gal_anti hFB hg) h hh
  obtain ⟨K₁, E₁, L₁, _, _, rfl, g₁, -, iE₁, dj₁, ra₁⟩ := rp l B (B ⊔ X) ι _ N f l24 base inferInstance gX₁
  have gL₁ : GalOver B (K₁ ⊔ E₁) := go_sup g₁ fun g _ h hh => conj_mem_galois_imaginaryQuadratic iE₁ g hh
  have gX₂ : GalOver B ((B ⊔ X) ⊔ (K₁ ⊔ E₁)) := go_sup gX₁ fun g hg h hh => gL₁.2 g hg h hh
  obtain ⟨K₂, E₂, L₂, _, _, rfl, g₂, -, iE₂, dj₂, ra₂⟩ := rp l B _ ι _ N f l24 base inferInstance gX₂
  have gL₂ : GalOver B (K₂ ⊔ E₂) := go_sup g₂ fun g _ h hh => conj_mem_galois_imaginaryQuadratic iE₂ g hh
  have x₁ : Gal (B ⊔ X) ≤ Gal X := Gal_anti le_sup_right
  have x₂ : Gal ((B ⊔ X) ⊔ (K₁ ⊔ E₁)) ≤ Gal X := Gal_anti (le_sup_right.trans le_sup_left)
  have y₂ : Gal ((B ⊔ X) ⊔ (K₁ ⊔ E₁)) ≤ Gal (K₁ ⊔ E₁) := Gal_anti le_sup_right
  have d₁ := disj_trans dB dj₁ x₁
  have d₂ := disj_trans dB dj₂ x₂
  have d₁₂ := disj_trans d₁ (disj_sup gL₁.1 dj₂ y₂ x₂) le_rfl
  have hF₁ := hFB.trans gL₁.1
  have hF₂ := hFB.trans gL₂.1
  have hF₁₂ : F ≤ (K₁ ⊔ E₁) ⊔ (K₂ ⊔ E₂) := hF₁.trans le_sup_left
  have fzU : ∀ {L : Fld}, F ≤ L → IsOpenKernelHom (Gal L) (red R) := fun hL =>
    ⟨fz.1.mono (Gal_anti hL), M, fM, fun g hg => hM g ⟨Gal_anti hL hg.1, hg.2⟩⟩
  have irU : ∀ {L : Fld}, F ≤ L → LinearlyDisjointFromGalois F L X → Irr (Gal L ⊓ Gal (cyc l)) (red R) := fun hL d =>
    irr_disj hL d hXc hXk fz.1 irr
  have big₁ := aq l _ (red R) (by omega) inferInstance (fzU hF₁) (irU hF₁ d₁)
  have big₂ := aq l _ (red R) (by omega) inferInstance (fzU hF₂) (irU hF₂ d₂)
  obtain ⟨Z, hZ⟩ := base.rat
  have hd : ∀ g ∈ Gal B, ek l g * (TensorProductLifting.tw (red R) ψ g).val.det = 1 := fun g hg => (hZ g hg).2
  obtain ⟨π₁, at₁⟩ := lift_p hAt hT ι tF t fz.1 tB hFB gL₁.1 fψ hd big₁ ra₁ (Qf _) (fun θ a => hQ _ θ hF₁ a)
    (Hl _ (idx_disj hF₁ d₁ hXc))
  obtain ⟨π₂, at₂⟩ := lift_p hAt hT ι tF t fz.1 tB hFB gL₂.1 fψ hd big₂ ra₂ (Qf _) (fun θ a => hQ _ θ hF₂ a)
    (Hl _ (idx_disj hF₂ d₂ hXc))
  obtain ⟨S, hS⟩ := t.ae
  have hFB' := Gal_anti hFB
  have i₁₂ := irU hF₁₂ d₁₂
  have m := eg l w B _ _ ι h R π₁ π₂ t.hw tB gL₁ gL₂ (fun g hg => let ⟨h, hh, e⟩ := dj₂ g hg; ⟨h, hh, y₂ e⟩)
    (t.rep.mono hFB') ⟨S, fun P hP o g hg => hS P hP o g ⟨hg.1, hFB' hg.2⟩⟩ (i₁₂.mono inf_le_left) at₁ at₂
  have iB : Irr (Gal B) (red R) := i₁₂.mono (inf_le_left.trans (Gal_anti (gL₁.1.trans le_sup_left)))
  exact su l w F B ι h R t.hw tF tB sB t.rep t.ae iB m
end TotallyRealModularity.ResidualReductionLemmas.LinearDisjointFontaineMazur
namespace TotallyRealModularity.ResiduallyIrreducible
open G ResidualDeterminantField ResidualReductionLemmas.LinearDisjointFontaineMazur
theorem fontaineMazurIrreducibleImplication_holds : FontaineMazurIrreducibleImplication := by
  intro lw lm hAt hT eg su aq be rp _
  refine ⟨fun l w _ F _ ι h R hl tF t fi irr => ?_, ?_⟩
  · exact core_i hAt hT eg su aq be rp hl tF t irr (fun L R' => AutomorphyLifting.HasFiniteInertiaImageAwayFromEll L R') (fun L θ le a => fin_tw le fi a)
      fun L _ _ _ π r R' h' cs ra a lf fi' p => lw l 2 L ι π r R' h' (by omega)
        (fun d => by have := Nat.le_of_dvd (by norm_num) d; omega) cs ra a lf fi' p
  · obtain ⟨C₀, lg⟩ := lm 2
    refine ⟨max 24 C₀, fun l w _ F _ ι h R hl tF t i4 irr => ?_⟩
    exact core_i hAt hT eg su aq be rp (lt_of_le_of_lt (le_max_left _ _) hl) tF t irr (fun _ _ => True)
      (fun _ _ _ _ => trivial) fun L _ _ e π r R' h' cs ra a lf _ p =>
        lg l L ι π r R' h' (lt_of_le_of_lt (le_max_right _ _) hl) (by norm_num) (by rw [e]; omega) cs ra a lf p
end TotallyRealModularity.ResiduallyIrreducible
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄ IsValuationRingOf SplC)
open DworkFamily (K0 Jac ActsOnRootsOfUnityByPow)
open DworkFamily.M (HasFrobeniusFixedEntries)
set_option linter.unusedSectionVars false
noncomputable section
open TotallyRealModularity.D TotallyRealModularity.D.p
open EllipticTateModule.TeichmullerQuadraticTwisting (nat_smul_mem off_smul)
open TotallyRealModularity.SolubleFieldChebotarev (max_smul)
namespace TotallyRealModularity.ResidualIrreducibilityPlaces

theorem finPlaces {F V : Fld} {Q : Ideal Zb → Prop} (fin : Finite (G ⧸ Gal V))
    (h : ∀ g ∈ Gal F, ∃ P, Q P ∧ P.IsMaximal ∧ ∃ φ ∈ Dec P, φ⁻¹ * g ∈ Gal V) :
    ∃ B₁ : Finset ℕ, ∀ g ∈ Gal F, ∃ P, (Q P ∧ ¬ Off B₁ P) ∧ ∃ φ ∈ Dec P, φ⁻¹ * g ∈ Gal V := by
  let I := {q : G ⧸ Gal V // ∃ g ∈ Gal F, (g : G ⧸ Gal V) = q}
  have ex : ∀ q : I, ∃ P, Q P ∧ P.IsMaximal ∧ ∃ φ ∈ Dec P, (φ : G ⧸ Gal V) = q.1 := fun ⟨_, g, a, e⟩ => by
    obtain ⟨P, c, m, φ, d, n⟩ := h g a
    exact ⟨P, c, m, φ, d, (QuotientGroup.eq.2 n).trans e⟩
  choose f hQ hm hf using ex
  have ex₂ : ∀ q : I, ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ f q := fun q => by
    have := hm q
    exact exists_prime_under (f q)
  choose p hp hP using ex₂
  have := Fintype.ofFinite I
  refine ⟨Finset.univ.image p, fun g a => ?_⟩
  obtain ⟨φ, d, e⟩ := hf ⟨g, g, a, rfl⟩
  exact ⟨_, ⟨hQ _, fun o => o _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (hp _) (hP _)⟩, φ, d, QuotientGroup.eq.1 e⟩

theorem irr_of {k : Type} [Field k] {B L V : Fld} {N : ℕ} {ρ : Rep 2 k} {H : Subgroup G} (hH : H ≤ Gal (B ⊔ cyc N))
    (hb : Irr H ρ) (dj : LinearlyDisjointFromGalois B L V) (BL : B ≤ L) (BV : B ≤ V) (CV : cyc N ≤ V) (hr : IsHom (Gal B) ρ)
    (kV : ∀ g ∈ Gal V, ρ g = 1) : Irr (Gal (L ⊔ cyc N)) ρ := fun W hW => hb W fun g hg v hv => by
  obtain ⟨g1, g2⟩ := mem_Gal_sup.1 (hH hg)
  obtain ⟨h, hL, m⟩ := dj g g1
  have e := hr h (Gal_anti BL hL) _ (Gal_anti BV m)
  rw [mul_inv_cancel_left, kV _ m, mul_one] at e
  have c : h ∈ Gal (cyc N) := by simpa using mul_mem g2 (inv_mem (Gal_anti CV m))
  rw [e]
  exact hW h (mem_Gal_sup.2 ⟨hL, c⟩) v hv
end TotallyRealModularity.ResidualIrreducibilityPlaces
namespace TotallyRealModularity
theorem potAutomorphyDisjointImplication_holds : ResiduallyIrreducible.PotAutomorphyDisjointImplication := by
  intro fam mon dv cur wt seed swp ⟨C, lft⟩ p _ F X ιp ρb N f hp bs fX gX
  have pp : p.Prime := Fact.out
  have p2 : p ≠ 2 := by omega
  have tF := bs.tr
  have fF := tF.1
  have nF : NumberField F := nf F
  have pr := bs.par
  have pN := bs.ndvd
  have ord := bs.ord
  have KE := bs.le
  have N7 := pr.2
  have N0 : 0 < N := by omega
  obtain ⟨c₀, φ₀, hφ₀⟩ : ∃ c, IsComplexConjugation₄ c := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  have hc₀ : IsComplexConjugation₄ c₀ := ⟨φ₀, hφ₀⟩
  have cF : c₀ ∈ Gal F := PolarisedDeformation.hf.tr_conj tF hc₀
  obtain ⟨Jp, hJp⟩ := fam p (DworkFamily.jOf ιp φ₀)
  obtain ⟨Fp⟩ := hJp N 2 (N - 1) pr.1 pN
  obtain ⟨Yp, mp⟩ := mon N p f _ Jp Fp pr pN hp ord
  have gFF : GalOver F F := ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
  have z1 : (0 : Qb) ^ N ≠ 1 := by rw [zero_pow N0.ne']; exact zero_ne_one
  have z0 := hom_red (dv N p _ _ Jp Fp Yp F 0 pr p2 mp tF KE (zero_mem _) z1 pN).1
  obtain ⟨T, sT, MT, kT⟩ := exSol (F := F) (M := F ⊔ cyc N) (r := red (WeightZeroOneTwistedFibre Fp 0)) (fd_sup tF.1 (fd_cyc N0))
    (Pg.go_sup gFF fun g _ => PolarisedDeformation.hf.normal_cyclotomicField N g)
    (fun a ha b hb => mem_Gal_sup.2 ⟨mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb), cyc_ab N0 a b⟩)
    (fz_mono z0 (Gal_anti le_sup_left)) fun a ha b hb => by
      simp only [red, ← map_mul, weightZeroOneTwistedFibre_zero_comm Fp (by omega) tF KE a ha b hb]
  have FT : F ≤ T := le_sup_left.trans MT
  have CT : cyc N ≤ T := le_sup_right.trans MT
  obtain ⟨hr, Nr, fNr, kr⟩ := id bs.fz
  obtain ⟨V, fV, le, nV, -⟩ := exists_normal' (fd_sup fX (fd_sup sT.2.1 fNr))
  have XV : X ≤ V := le_sup_left.trans le
  have TV : T ≤ V := (le_sup_left.trans le_sup_right).trans le
  have FV := FT.trans TV
  have CV := CT.trans TV
  have kV : ∀ g ∈ Gal V, ρb g = 1 := fun g hg =>
    kr g ⟨Gal_anti FV hg, Gal_anti ((le_sup_right.trans le_sup_right).trans le) hg⟩
  obtain ⟨l, lp, hl, sl, l1⟩ := exL chebotarevDegreeOne_holds fV nV N0 CV ((p ^ f) ^ 2 + (4 * N + 7) + C + 24)
  have := Fact.mk lp
  have lN : ¬ l ∣ N := fun d => by have := Nat.le_of_dvd N0 d; omega
  have l2 : l ≠ 2 := by omega
  obtain ⟨ιl⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨Jl, hJl⟩ := fam l (DworkFamily.jOf ιl φ₀)
  obtain ⟨Fl⟩ := hJl N 2 (N - 1) pr.1 lN
  obtain ⟨Yl, ml⟩ := mon N l 1 _ Jl Fl pr lN (by omega) (ord_one (by omega) l1)
  rw [pow_one] at ml
  obtain ⟨Z, hZ⟩ := bs.rat
  obtain ⟨F', a, gF', tF', aF, aN, ip, il, hl', hP'⟩ := cur N p (p ^ f) l _ _ Jp Jl Fp Fl Yp Yl F V ρb Z
    (insert l (Finset.range (N + 1))) pr p2 pN lN ⟨f, ord.2.1, rfl⟩ (by omega) mp ml tF KE bs.fz hZ fV (nV.over FV)
    fun P m h σ hσ => ⟨kV σ (sl P m h hσ.1), kT σ (Gal_anti TV (sl P m h hσ.1))⟩
  obtain ⟨K', gK', lK', tK', -, dK'⟩ := SolubleFieldChebotarev.core (l := l) gF'.1 tF'
  have fin : Finite (G ⧸ Gal V) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal V)
  obtain ⟨Q, hQ⟩ : ∃ Q : Ideal Zb → Prop, ∀ P, Q P ↔ P.IsMaximal ∧ Off (insert l (Finset.range (N + 1))) P ∧
    ∀ s ∈ Gal F, Dec (s • P) ≤ Gal F' ∧ Unram F' (s • P) (WeightZeroOneTwistedFibre Fl a) := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨B₁, cS⟩ := ResidualIrreducibilityPlaces.finPlaces (F := F) (V := V) (Q := Q) fin fun g hg => by
    obtain ⟨P, φ, m, o, fr, e, d⟩ := hP' g hg
    exact ⟨P, (hQ P).2 ⟨m, o, d⟩, m, φ, frob_Dec fr, e⟩
  obtain ⟨S, hS⟩ : ∃ S : Set (Ideal Zb), ∀ P, P ∈ S ↔ Q P ∧ ¬ Off B₁ P := ⟨Set.ofPred _, fun _ => Iff.rfl⟩
  simp only [← hS] at cS
  have sS : ∀ P ∈ S, ∀ g ∈ Gal F, g • P ∈ S := fun P h g hg => by
    obtain ⟨q, o⟩ := (hS P).1 h
    obtain ⟨m, o1, d⟩ := (hQ P).1 q
    exact (hS _).2 ⟨(hQ _).2 ⟨max_smul m g, (off_smul g).2 o1, fun s hs => by
      rw [← mul_smul]; exact d _ (mul_mem hs hg)⟩, by rw [off_smul]; exact o⟩
  have dS : ∀ P ∈ S, Dec P ≤ Gal K' := fun P h => dK' P fun x hx => (((hQ P).1 ((hS P).1 h).1).2.2 x hx).1
  have spl : SplC l K' := fun P m h => dK' P fun x hx y hy =>
    (hl' (x • P) (max_smul m x) ((nat_smul_mem _ _).2 h)).1
      ⟨hy, Gal_anti FV (sl _ (max_smul m x) ((nat_smul_mem _ _).2 h) hy)⟩
  have nK' : NumberField K' := { to_finiteDimensional := tK'.1 }
  have KK : K0 N 2 (N - 1) ≤ K' := KE.trans (gF'.1.trans lK')
  obtain ⟨r0, -, d0, -⟩ := dv N l l _ Jl Fl Yl K' 0 pr l2 ml tK' KK (zero_mem _) z1 lN
  obtain ⟨ra, ua, da, -⟩ := dv N l l _ Jl Fl Yl K' a pr l2 ml tK' KK (lK' aF) aN lN
  obtain ⟨s1, s2⟩ := seed N l _ Jl Fl ιl pr l1 (by omega)
  obtain ⟨π₀, w₀, sp₀, fr₀⟩ := s1 K' tK' KK spl d0
  have il' := il.mono (Gal_anti lK')
  obtain ⟨K, E₀, nK, π, gK, lK, tK, iq, dL, w, at'⟩ := lft l F K' ιl π₀ (WeightZeroOneTwistedFibre Fl 0) (WeightZeroOneTwistedFibre Fl a) S B₁ (by omega) gK' tK'
    (Pg.unramIn_of_SplC spl) w₀
    (fun P m h => ⟨sp₀ P m fun b => lN (dvd_of m lp h b), wt N l _ Jl Fl K' P a pr l1 (by omega) tK'.1 KK m h
      (spl P m h) (lK' aF) (hl' P m h).2 (il'.mono inf_le_right)⟩) r0 ra fr₀ ua da il'
    (fun P h => by
      obtain ⟨q, o⟩ := (hS P).1 h
      obtain ⟨m, x, d⟩ := (hQ P).1 q
      obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.not_mem_and_off_of_off_insert lp x
      have u := (d 1 (one_mem _)).2
      rw [one_smul] at u
      exact ⟨m, o1, o, dS P h, sp₀ P m (natCast_notMem_of_off_range m N0 o2), fun g hg => u g ⟨hg.1, Gal_anti lK' hg.2⟩, sS P h⟩)
    fun L fL le uL dL => s2 L fL (KK.trans le) uL (by
      obtain ⟨P, h, φ, d, m⟩ := cS c₀ cF
      exact ⟨φ, dL P h d, fun e => cc_out (N := N) (by omega) hc₀
        (by simpa using mul_mem e (Gal_anti CV m))⟩)
  have fL : FiniteDimensional ℚ ↥(K ⊔ E₀) := fd_sup tK.1 iq.fd
  have nL : NumberField (K ⊔ E₀ : Fld) := { to_finiteDimensional := fL }
  have cL : IsCMField (K ⊔ E₀ : Fld) := (AutomorphicRepresentationsGL.La.plus_sup tK iq).2
  have dj : LinearlyDisjointFromGalois F (K ⊔ E₀) V := fun g hg => by
    obtain ⟨P, hP, φ, d, m⟩ := cS g hg
    exact ⟨φ, dL P hP d, m⟩
  have irr : Irr (Gal (K ⊔ E₀ ⊔ cyc N)) ρb :=
    ResidualIrreducibilityPlaces.irr_of inf_le_left bs.irr dj (gK.1.trans le_sup_left) FV CV hr kV
  have FK : F' ≤ K := lK'.trans lK
  exact ⟨K, E₀, _, nL, cL, rfl, gK, tK, iq, fun g hg => (dj g hg).imp fun _ h => ⟨h.1, Gal_anti XV h.2⟩,
    swp N p l _ _ Jp Jl Fp Fl ιp ιl K E₀ _ π a ρb pr p2 pN lN (fun x => by simp [DworkFamily.jOf]) rfl tK iq (KK.trans lK) (FK aF) aN
      w at' (ip.mono (Gal_anti FK)) irr⟩
end TotallyRealModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace TotallyRealModularity.AuxiliaryCharacterExistence.CharacterExponent
variable {l : ℕ} [Fact l.Prime]

theorem char_res : CharP (kl l) l := by
  refine (CharP.charP_iff_prime_eq_zero Fact.out).2 ?_
  rw [← map_natCast (IsLocalRing.residue (Ol l)), IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff, ← (Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one]
  show Valued.v ((l : ℕ) : Ql l) < 1
  rw [PadicAlgCl.valuation_p]
  have := (Fact.out : l.Prime).one_lt
  rw [one_div]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast this)

theorem prim_two (hl : l ≠ 2) (k : ℕ) : ∃ ζ : (kl l)ˣ, IsPrimitiveRoot ζ (2 ^ k) := by
  have := char_res (l := l)
  have hp : l.Prime := Fact.out
  have : IsAlgClosed (kl l) := ValuationSubring.isAlgClosed_residueField _
  have n0 : ((2 ^ k : ℕ) : kl l) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (kl l) l]
    intro h
    exact hl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h))
  have : NeZero ((2 ^ k : ℕ) : kl l) := ⟨n0⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic (2 ^ k) (kl l))
    (Polynomial.degree_cyclotomic_pos (2 ^ k) (kl l) (by positivity)).ne.symm
  have hz' : IsPrimitiveRoot z (2 ^ k) := (Polynomial.isRoot_cyclotomic_iff).1 hz
  exact ⟨(hz'.isUnit (by positivity)).unit, hz'.isUnit_unit (by positivity)⟩

theorem off_big {P : Ideal Zb} (hP : P.IsMaximal) {p : ℕ} (hp : p.Prime) (hpP : (p : Zb) ∈ P) (B : Finset ℕ)
    (hB : ∀ q ∈ B, q < p) : Off B P := by
  intro q hq hqp hqP
  have ne : p ≠ q := (hB q hq).ne'
  have c : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hqp).2 ne)
  obtain ⟨a, b, hab⟩ := c.map (Int.castRingHom Zb)
  simp only [eq_intCast, Int.cast_natCast] at hab
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (hab ▸ P.add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ hqP)))

theorem chi_ex {p : ℕ} [Fact p.Prime] {e : ℕ} (hd : 2 ^ (e + 2) ∣ p - 1) {ζ : (kl l)ˣ} (hζ : IsPrimitiveRoot ζ (2 ^ (e + 1))) :
    ∃ χ : (ZMod p)ˣ →* (kl l)ˣ, (∀ a, a ^ 2 = 1 → χ a = 1) ∧ (∀ a, χ a ^ 2 ^ (e + 1) = 1) ∧
      ∀ w : (kl l)ˣ, w ^ 2 ^ e = 1 → ∃ a, (χ a ^ 2)⁻¹ = w := by
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have oγ : orderOf γ = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hγ, Nat.card_eq_fintype_card, ZMod.card_units]
  have oζ : orderOf ζ = 2 ^ (e + 1) := hζ.eq_orderOf.symm
  have dv : orderOf ζ ∣ orderOf γ := by
    rw [oζ, oγ]; exact (pow_dvd_pow 2 (Nat.le_succ _)).trans hd
  refine ⟨monoidHomOfForallMemZpowers hγ dv, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hγ a)
    rw [map_zpow, monoidHomOfForallMemZpowers_apply_gen]
    have h2 : ((p - 1 : ℕ) : ℤ) ∣ j * 2 := by
      rw [← oγ]; exact orderOf_dvd_iff_zpow_eq_one.2 (by rw [zpow_mul]; exact_mod_cast ha)
    have h3 : ((2 ^ (e + 1) : ℕ) : ℤ) * 2 ∣ j * 2 := by
      refine dvd_trans ?_ h2
      rw [show ((2 ^ (e + 1) : ℕ) : ℤ) * 2 = ((2 ^ (e + 2) : ℕ) : ℤ) by push_cast; ring]
      exact_mod_cast hd
    have h4 := (mul_dvd_mul_iff_right (two_ne_zero : (2 : ℤ) ≠ 0)).1 h3
    rw [← oζ] at h4
    exact orderOf_dvd_iff_zpow_eq_one.1 h4
  · intro a
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hγ a)
    rw [map_zpow, monoidHomOfForallMemZpowers_apply_gen, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
      zpow_natCast, hζ.pow_eq_one, one_zpow]
  · intro w hw
    have hz : IsPrimitiveRoot (ζ : kl l) (2 ^ (e + 1)) := IsPrimitiveRoot.coe_units_iff.2 hζ
    have hz2 : IsPrimitiveRoot ((ζ : kl l) ^ 2) (2 ^ e) := hz.pow (by positivity) (by ring)
    have : NeZero (2 ^ e) := ⟨by positivity⟩
    obtain ⟨i, -, hi⟩ := hz2.eq_pow_of_pow_eq_one (ξ := (w : kl l)) (by rw [← Units.val_pow_eq_pow_val, hw]; rfl)
    refine ⟨(γ ^ i)⁻¹, Units.ext ?_⟩
    rw [map_inv, map_pow, monoidHomOfForallMemZpowers_apply_gen, inv_pow, inv_inv, ← hi]
    push_cast; ring

theorem hom_pow {H : Subgroup G} {A : Type} [Group A] {r : G → A} (h : IsHom H r) {g : G} (hg : g ∈ H) (n : ℕ) :
    r (g ^ n) = r g ^ n := by
  induction n with
  | zero =>
    have e := h 1 H.one_mem 1 H.one_mem
    rw [mul_one] at e
    rw [pow_zero, pow_zero]
    exact mul_left_cancel (a := r 1) (by rw [mul_one]; exact e.symm)
  | succ n ih => rw [pow_succ, h _ (H.pow_mem hg n) _ hg, ih, pow_succ]

theorem exp_ex {F : Fld} (fF : FiniteDimensional ℚ F) {A : Type} [Group A] {δ : G → A} (hδ : EllipticTateModule.IsOpenKernelHom (Gal F) δ) :
    ∃ K : ℕ, 0 < K ∧ ∀ g ∈ Gal F, δ g ^ K = 1 := by
  obtain ⟨hh, N, fN, hN⟩ := hδ
  have : Finite (G ⧸ (Gal F ⊓ Gal N)) := Subgroup.quotient_finite_of_isOpen _
    ((IntermediateField.fixingSubgroup_isOpen F).inter (IntermediateField.fixingSubgroup_isOpen N))
  have : (Gal F ⊓ Gal N).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨n, hn⟩ : ∃ n, (Gal F ⊓ Gal N).normalCore.index = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  refine ⟨n + 1, n.succ_pos, fun g hg => ?_⟩
  have m : g ^ (n + 1) ∈ Gal F ⊓ Gal N := Subgroup.normalCore_le _ (hn ▸ Subgroup.pow_index_mem _ g)
  rw [← hom_pow hh hg, hN _ m]

end TotallyRealModularity.AuxiliaryCharacterExistence.CharacterExponent
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open TotallyRealModularity.AuxiliaryCharacterExistence.CharacterExponent
noncomputable section
namespace TotallyRealModularity.AuxiliaryCharacterExistence.CharacterSquareRoot

theorem cc_sq {c : G} (hc : EllipticTateModule.IsComplexConjugation₄ c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  ext z
  apply φ.injective
  simp only [AlgEquiv.mul_apply, AlgEquiv.one_apply, hφ, star_star]

theorem fd_le {A B : Fld} (h : A ≤ B) (fB : FiniteDimensional ℚ B) : FiniteDimensional ℚ A :=
  Module.Finite.of_injective (IntermediateField.inclusion h).toLinearMap (IntermediateField.inclusion h).injective

theorem sqrt_main : TotallyRealModularity.ResiduallyIrreducible.EvenCharacterSquareRealQuadratic := by
  intro l _ F X δ hl hF hX hXg hδ hc0
  have fF := hF.1
  obtain ⟨K, K0, hK⟩ := exp_ex fF hδ
  obtain ⟨e, m, hm, hKe⟩ := Nat.exists_eq_two_pow_mul_odd K0.ne'
  obtain ⟨hh, N, fN, hN⟩ := hδ
  obtain ⟨BX, hBX⟩ := AutomorphicRepresentationsGL.ae_Ine_le_gal hX
  obtain ⟨BN, hBN⟩ := AutomorphicRepresentationsGL.ae_Ine_le_gal fN
  obtain ⟨p, hp, hpB, hp1⟩ := Nat.exists_prime_gt_modEq_one ((BX ∪ BN).sup id) (k := 2 ^ (e + 2)) (by positivity)
  have : Fact p.Prime := ⟨hp⟩
  have hd : 2 ^ (e + 2) ∣ p - 1 := (Nat.modEq_iff_dvd' hp.one_lt.le).1 hp1.symm
  obtain ⟨ζ, hζ⟩ := prim_two hl (e + 1)
  obtain ⟨χ, hχ1, hχ2, hχ3⟩ := chi_ex hd hζ
  obtain ⟨P, hP, hpP⟩ := AutomorphyLiftingStatement.exists_over hp
  have off : ∀ B ⊆ BX ∪ BN, Off B P := fun B hB =>
    off_big hP hp hpP B fun q hq => lt_of_le_of_lt (Finset.le_sup (f := id) (hB hq)) hpB
  have iX : Ine P ≤ Gal X := hBX P hP (off _ Finset.subset_union_left)
  have iN : Ine P ≤ Gal N := hBN P hP (off _ Finset.subset_union_right)
  let θ : G →* (kl l)ˣ := χ.comp (modCyclotomicCharacter p)
  have hθ : ∀ g, θ g = χ (modCyclotomicCharacter p g) := fun _ => rfl
  let β : Gal F →* (kl l)ˣ := MonoidHom.mk' (fun g => δ g ^ m * (θ g ^ 2)⁻¹) (fun a b => by
    simp only [Subgroup.coe_mul, hh a a.2 b b.2, map_mul, mul_pow, mul_inv]; ac_rfl)
  have hβ : ∀ g (hg : g ∈ Gal F), β ⟨g, hg⟩ = δ g ^ m * (θ g ^ 2)⁻¹ := fun _ _ => rfl
  let H : Subgroup G := β.ker.map (Gal F).subtype
  have memH : ∀ g, g ∈ H ↔ ∃ hg : g ∈ Gal F, β ⟨g, hg⟩ = 1 := fun g => by
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩
    · rintro ⟨hg, h1⟩; exact ⟨⟨g, hg⟩, h1, rfl⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let L : Fld := F ⊔ N ⊔ cyc p
  have fL : FiniteDimensional ℚ L := inferInstance
  have inL : ∀ g ∈ Gal L, g ∈ Gal F ∧ δ g = 1 ∧ θ g = 1 := fun g hg => by
    have gF : g ∈ Gal F := EllipticTateModule.CMCurveGaloisSide.gal_le.2 (le_sup_left.trans le_sup_left) hg
    have gN : g ∈ Gal N := EllipticTateModule.CMCurveGaloisSide.gal_le.2 (le_sup_right.trans le_sup_left) hg
    have gC : g ∈ Gal (cyc p) := EllipticTateModule.CMCurveGaloisSide.gal_le.2 le_sup_right hg
    refine ⟨gF, hN g ⟨gF, gN⟩, ?_⟩
    rw [hθ, EllipticTateModule.BigImagePersistence.mem_cyc.1 gC, map_one]
  have LH : Gal L ≤ H := fun g hg => by
    obtain ⟨gF, d1, t1⟩ := inL g hg
    exact (memH g).2 ⟨gF, by rw [hβ, d1, t1]; simp⟩
  obtain ⟨F', hF'L, hF'⟩ := EllipticTateModule.CMCurveGaloisSide.fix H LH
  have fF' : FiniteDimensional ℚ F' := fd_le hF'L fL
  have HF : H ≤ Gal F := Subgroup.map_subtype_le _
  have mF' : ∀ g ∈ Gal F', ∃ hg : g ∈ Gal F, β ⟨g, hg⟩ = 1 := fun g hg => (memH g).1 (hF' ▸ hg)
  have trF' : TR F' := PolarisedDeformation.ke.tr_of_conj fF' fun c hc => by
    have cF : c ∈ Gal F := (EllipticTateModule.InertPlaceTraceZero.exists_field_rootsOfUnity_sq_eq_one F hF).2.1 c hc
    have t1 : θ c = 1 := by
      rw [hθ]; exact hχ1 _ (by rw [sq, ← map_mul, cc_sq hc, map_one])
    rw [hF']
    exact (memH c).2 ⟨cF, by rw [hβ, hc0 c hc, t1]; simp⟩
  have sol : SolStep F F' := by
    refine ⟨EllipticTateModule.CMCurveGaloisSide.gal_le.1 (hF'.le.trans HF), fF', ?_⟩
    have e1 : (Gal F').subgroupOf (Gal F) = β.ker := by
      ext x
      rw [Subgroup.mem_subgroupOf, hF', memH, MonoidHom.mem_ker]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩
    have key : ∀ Q : Subgroup (Gal F), Q = β.ker → ∃ _ : Q.Normal, Group.IsSolvable (Gal F ⧸ Q) := by
      rintro Q rfl
      exact ⟨inferInstance, Group.isSolvable_of_isSolvable_injective (QuotientGroup.kerLift_injective β)⟩
    exact key _ e1
  refine ⟨F', fun g => θ g * (δ g ^ (m / 2))⁻¹, trF', sol, ?_, ⟨fun a ha b hb => ?_, L, fL, fun g hg => ?_⟩, fun g hg => ?_⟩
  ·
    intro g hg
    have hw : (β ⟨g, hg⟩) ^ 2 ^ e = 1 := by
      rw [hβ, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm m, ← hKe, hK g hg,
        show 2 * 2 ^ e = 2 ^ (e + 1) by ring, hθ, hχ2, inv_one, one_mul]
    obtain ⟨a, ha⟩ := hχ3 _ hw
    obtain ⟨u, hu⟩ := EllipticTateModule.BigImagePersistence.unitsToZMod_surjective (l := p) a
    obtain ⟨x, hxI, hxu⟩ := EllipticTateModule.InertiaCyclotomicReciprocity.cyclotomic_surjective_on_inertia P hP hpP u
    have xX := iX hxI
    have xF : x ∈ Gal F := EllipticTateModule.CMCurveGaloisSide.gal_le.2 hXg.1 xX
    have ex : modCyclotomicCharacter p x = a := by rw [← EllipticTateModule.BigImagePersistence.um_ez_eq_modCyclotomicCharacter, hxu, hu]
    have bx : β ⟨x, xF⟩ = β ⟨g, hg⟩ := by
      rw [hβ, hN x ⟨xF, iN hxI⟩, one_pow, one_mul, hθ, ex, ha]
    have gx : g * x⁻¹ ∈ Gal F := mul_mem hg (inv_mem xF)
    have e1 : β ⟨g * x⁻¹, gx⟩ * β ⟨x, xF⟩ = β ⟨g, hg⟩ := by
      rw [← map_mul]; congr 1; ext; simp
    rw [bx] at e1
    have hb : β ⟨g * x⁻¹, gx⟩ = 1 := mul_eq_right.1 e1
    exact ⟨g * x⁻¹, by rw [hF']; exact (memH _).2 ⟨gx, hb⟩, by simpa [mul_assoc] using xX⟩
  ·
    obtain ⟨aF, -⟩ := mF' a ha
    obtain ⟨bF, -⟩ := mF' b hb
    simp only [map_mul, hh a aF b bF, mul_pow, mul_inv]; ac_rfl
  · obtain ⟨-, d1, t1⟩ := inL g hg.2
    simp [d1, t1]
  · obtain ⟨gF, h1⟩ := mF' g hg
    rw [hβ, mul_inv_eq_one] at h1
    rw [mul_pow, inv_pow, ← pow_mul, ← h1, mul_inv_eq_iff_eq_mul, ← pow_succ', mul_comm (m / 2) 2,
      Nat.two_mul_div_two_add_one_of_odd hm]

end TotallyRealModularity.AuxiliaryCharacterExistence.CharacterSquareRoot

namespace TotallyRealModularity
theorem sqrtX : TotallyRealModularity.ResiduallyIrreducible.EvenCharacterSquareRealQuadratic := TotallyRealModularity.AuxiliaryCharacterExistence.CharacterSquareRoot.sqrt_main
end TotallyRealModularity
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial IsDedekindDomain
noncomputable section
namespace TotallyRealModularity
namespace IrreducibleLiftMain
variable {p : ℕ} [Fact p.Prime]

theorem irr_of {F : Fld} {rb : Rep 2 (kl p)} (h : ResiduallyIrreducible.ResiduallyIrreducibleStatements.IrrCyc F rb) : Irr (Gal F ⊓ Gal (cyc p)) rb := by
  intro V hV
  by_contra hc
  obtain ⟨h0, h1⟩ := not_or.1 hc
  obtain ⟨v, hv, v0⟩ := V.ne_bot_iff.1 h0
  have hs : V = Submodule.span (kl p) {v} := by
    refine (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 hv) ?_).symm
    have a : Module.finrank (kl p) V < 2 := by
      have := Submodule.finrank_lt h1
      simpa using this
    rw [finrank_span_singleton v0]
    omega
  obtain ⟨g, hg, hn⟩ := h v v0
  have := hV g hg v hv
  rw [hs] at this
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
  exact hn c hc.symm

theorem rel_of {F : Fld} [NumberField F] (h : 4 < F.relfinrank (F ⊔ cyc p)) : 4 < (Gal (cyc p)).relIndex (Gal F) := by
  have : FiniteDimensional ℚ (F ⊔ cyc p : Fld) := IntermediateField.finiteDimensional_sup _ _
  rwa [(relfinrank_eq le_sup_left).1, Gal_sup, inf_comm, Subgroup.inf_relIndex_right] at h
end IrreducibleLiftMain

theorem fontaineMazurIrreducibleTransfer_holds : ResiduallyIrreducible.FontaineMazurIrreducibleTransfer := by
  intro h m u
  refine ⟨?_, ?_⟩
  · intro p _ w μ F _ _ ι r h24 g ic hfin
    have t := GoodModelTransport.potCrystallineRegularWeightRep_of_geometric g
    have hX : ∀ x ∈ Gal F, gen r x = 1 * AutomorphyLifting.LiftingStatements.gen r x * 1⁻¹ := fun x _ => by rw [one_mul, inv_one, mul_one]; rfl
    have fi : AutomorphyLifting.HasFiniteInertiaImageAwayFromEll F r := fun P hP hl => DworkFamily.SatakeParameterLemmas.fin_lift g.rep hX (P := P) (by
      have := (hfin P hP hl).image (Matrix.GeneralLinearGroup.map (AutomorphyLifting.LiftingStatements.LadicAlgClValuationRing p).subtype)
      rwa [Set.image_image] at this)
    obtain ⟨π, hπ⟩ := h p w F ι μ r h24 ⟨inferInstance, inferInstance⟩ t fi (IrreducibleLiftMain.irr_of ic)
    exact GoodModelTransport.mod_of hπ u
  · obtain ⟨C, hC⟩ := m
    refine ⟨C, ?_⟩
    intro p _ w μ F _ _ ι r hp hr g ic
    obtain ⟨π, hπ⟩ := hC p w F ι μ r hp ⟨inferInstance, inferInstance⟩ (GoodModelTransport.potCrystallineRegularWeightRep_of_geometric g) (IrreducibleLiftMain.rel_of hr) (IrreducibleLiftMain.irr_of ic)
    exact GoodModelTransport.mod_of hπ u
end TotallyRealModularity
end
end
section
open scoped Matrix Pointwise Classical nonZeroDivisors
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder IsQuadraticExtensionFld IsOpenKernelHom)
open EllipticTateModule.BigImagePersistence TotallyRealModularity.G TotallyRealModularity.ResidualCompatibleSystem TotallyRealModularity.ResiduallyIrreducible
noncomputable section
namespace TotallyRealModularity.ResidualCompatibleSystem₂.CompatibleSystemResidualIrreducible
variable {l : ℕ} [Fact l.Prime]

theorem tau_of {F M : Fld} [FiniteDimensional ℚ F] (hc : Nat.card (F →+* M) = Module.finrank ℚ F)
    (ι : Ql l ≃+* ℂ) (lam : M →+* ℚ_[l]) (j : F →+* Ql l) :
    ∃ τ : F →+* M, ∀ x, j x = algebraMap ℚ_[l] (Ql l) (lam (τ x)) := by
  have : IsAlgClosed (Ql l) := IsAlgClosed.of_ringEquiv _ _ ι.symm
  have p0 : 0 < Module.finrank ℚ F := Module.finrank_pos
  have f1 : Finite (F →+* M) := Nat.finite_of_card_ne_zero (by omega)
  have e : Nat.card (F →+* Ql l) = Module.finrank ℚ F := by
    rw [Nat.card_congr (RingHom.equivRatAlgHom F (Ql l)), Nat.card_eq_fintype_card, AlgHom.card]
  have f2 : Finite (F →+* Ql l) := Nat.finite_of_card_ne_zero (by omega)
  let f : (F →+* M) → (F →+* Ql l) := fun τ => (algebraMap ℚ_[l] (Ql l)).comp (lam.comp τ)
  have inj : Function.Injective f := fun a b e => RingHom.ext fun x =>
    lam.injective ((algebraMap ℚ_[l] (Ql l)).injective (DFunLike.congr_fun e x))
  obtain ⟨τ, rfl⟩ := ((Nat.bijective_iff_injective_and_card f).2 ⟨inj, by rw [hc, e]⟩).2 j
  exact ⟨τ, fun x => rfl⟩

theorem ext_of {F : Fld} (ι : Ql l ≃+* ℂ) (i : F →+* Ql l) : ∃ j : Qb →+* Ql l, ∀ x : F, j x = i x := by
  have : IsAlgClosed (Ql l) := IsAlgClosed.of_ringEquiv _ _ ι.symm
  let _ := i.toAlgebra
  have : Algebra.IsAlgebraic F Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  exact ⟨(IsAlgClosed.lift (R := F) (S := Qb) (M := Ql l)).toRingHom, fun x =>
    (IsAlgClosed.lift (R := F) (S := Qb) (M := Ql l)).commutes x⟩

def SysAt (F M : Fld) (μ : (F →+* M) → Multiset ℤ) (a d : Ideal Zb → M) (B : Finset ℕ) (lam : M →+* ℚ_[l])
    (r : G → GL (Fin 2) ℤ_[l]) : Prop :=
  DworkFamily.St.IsRep F (FontaineMazurStatements.ext r) ∧ (∀ c, FontaineMazurStatements.IsComplexConjugation₂ c → (FontaineMazurStatements.ext r c).val.det = -1) ∧
    (∀ P : Ideal Zb, P.IsMaximal → DworkFamily.St.Off B P → (l : Zb) ∉ P → (∀ g ∈ DworkFamily.St.Ine P ⊓ DworkFamily.St.Gal F, r g = 1) ∧
      ∀ s, DworkFamily.St.IsFrob F P s → (FontaineMazurStatements.ext r s⁻¹).val.trace = algebraMap ℚ_[l] (Ql l) (lam (a P)) ∧
        (FontaineMazurStatements.ext r s⁻¹).val.det = algebraMap ℚ_[l] (Ql l) (lam (d P))) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ j, DworkFamily.St.Ind j P →
      DworkFamily.St.IsCrystallineRep (DworkFamily.St.localGaloisSubgroup j F P) (DworkFamily.St.pullbackToLocalGalois j (FontaineMazurStatements.ext r)) ∧
      DworkFamily.St.IsDeRhamLocalRep (DworkFamily.St.localGaloisSubgroup j F P) (DworkFamily.St.pullbackToLocalGalois j (FontaineMazurStatements.ext r)) ∧ ∀ τ : F →+* M,
        (∀ x : F, j x = algebraMap ℚ_[l] (Ql l) (lam (τ x))) →
        DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup j F P) (DworkFamily.St.pullbackToLocalGalois j (FontaineMazurStatements.ext r)) 1 (μ τ)

variable {w : ℕ} {F M : Fld} {μ : (F →+* M) → Multiset ℤ} {a d : Ideal Zb → M} {B : Finset ℕ}
  {lam : M →+* ℚ_[l]} {r : G → GL (Fin 2) ℤ_[l]}

theorem rep_of (h : DworkFamily.St.IsRep F (FontaineMazurStatements.ext r)) : IsRep (Gal F) (repOverIntegralClosure r) := by
  refine ⟨fun x hx y hy => ?_, ?_⟩
  · have e : r (x * y) = r x * r y := generalLinearGroup_map_jq_injective (by rw [map_mul]; exact h.1 x hx y hy)
    show Matrix.GeneralLinearGroup.map _ _ = _
    rw [e, map_mul]; rfl
  · rw [gen_ext]; exact h.2

theorem frob_eq {P : Ideal Zb} {s : G} (h : (FontaineMazurStatements.ext r s).val.trace = algebraMap ℚ_[l] (Ql l) (lam (a P)) ∧
    (FontaineMazurStatements.ext r s).val.det = algebraMap ℚ_[l] (Ql l) (lam (d P))) :
    (((r s).val.trace : ℤ_[l]) : ℚ_[l]) = lam (a P) ∧ (((r s).val.det : ℤ_[l]) : ℚ_[l]) = lam (d P) :=
  ⟨(algebraMap ℚ_[l] (Ql l)).injective ((ext_tr r _).symm.trans h.1),
    (algebraMap ℚ_[l] (Ql l)).injective ((ext_det r _).symm.trans h.2)⟩

theorem mem_of (h : SysAt F M μ a d B lam r) (fd : FiniteDimensional ℚ F) (ι : Ql l ≃+* ℂ)
    (hc : Nat.card (F →+* M) = Module.finrank ℚ F)
    (hμ : ∀ τ, ∃ x y : ℤ, 0 ≤ x ∧ x < y ∧ x + y = w ∧ μ τ = {x, y}) : CrystallineSystemMemberRegular w F M a d B lam r := by
  obtain ⟨h1, -, h3, h4⟩ := h
  have rp := rep_of h1
  choose th hth using fun j : Qb →+* Ql l => tau_of hc ι lam (j.comp (algebraMap F Qb))
  refine ⟨rp, fun P hP off hl => ⟨(h3 P hP off hl).1, fun φ hφ => frob_eq ((h3 P hP off hl).2 φ hφ)⟩,
    fun j => μ (th j), fun j => hμ _, fun P hP hl => ?_⟩
  have hloc : PadicHodge.Loc l F P (repOverIntegralClosure r) := ⟨fd, hP, hl, fun x hx y hy => rp.1 x hx.2 y hy.2, rp.2.mono fun x hx => hx.2⟩
  have e : ∀ j, PadicHodge.localPullbackRep j (repOverIntegralClosure r) = DworkFamily.St.pullbackToLocalGalois j (FontaineMazurStatements.ext r) := fun j => funext fun γ => congrFun (gen_ext r) _
  refine ⟨⟨hloc, fun j hj => ?_⟩, hloc, fun j hj => ?_⟩
  · rw [e]; exact (h4 P hP hl j hj).1
  · rw [e]; exact ⟨(h4 P hP hl j hj).2.1, (h4 P hP hl j hj).2.2 _ (hth j)⟩

theorem eps_eq (hk : FiniteDimensional ℚ F) {P : Ideal Zb} {φ : G} (hP : P.IsMaximal) (lP : (l : Zb) ∉ P)
    (hφ : IsFrob F P φ) : eps l φ = normOfPlaceUnder F P := by
  have e := TotallyRealModularity.ResidualImagePowerSums.ez_eq_qP_of_isFrob (l := l) hk hP lP hφ
  show algebraMap ℚ_[l] (Ql l) (((ez l φ : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) = _
  rw [e]; simp

theorem eps_mul_inv (g : G) : eps l g⁻¹ * eps l g = 1 := by
  have e : AlgEquiv.toRingEquiv (1 : G) = 1 := rfl
  rw [← GaloisComparison.eps_mul, inv_mul_cancel]
  simp [eps, e]

theorem det_pow (hk : FiniteDimensional ℚ F) (h : SysAt F M μ a d B lam r) {n : ℕ}
    (hd : ∀ P : Ideal Zb, P.IsMaximal → Off B P → d P ^ n = (normOfPlaceUnder F P : M) ^ (w * n)) :
    ∀ g ∈ Gal F, ((FontaineMazurStatements.ext r g).val.det * eps l g ^ w) ^ n = 1 := by
  have c : Continuous fun g : Gal F => (FontaineMazurStatements.ext r g).val := h.1.2.domRestrict
  have hZ : IsClosed {g : Gal F | ((FontaineMazurStatements.ext r g).val.det * eps l g ^ w) ^ n = 1} :=
    isClosed_eq ((c.matrix_det.mul (((GaloisComparison.eps_cont l).comp continuous_subtype_val).pow w)).pow n) continuous_const
  have := hk
  have all := EllipticTateModule.ImaginaryQuadraticHeckeChar.mem_of_isClosed_of_frobenius_inv_mem (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (insert l (B.filter Nat.Prime))
    (by simp +contextual [(Fact.out : l.Prime)]) hZ fun P hP off φ hφ => by
      have ho : Off B P := fun p h h' => off p (by simp [h, h'])
      have lP := off l (by simp)
      have e2 := ((h.2.2.1 P hP ho lP).2 φ hφ).2
      have e3 := eps_eq hk hP lP hφ
      have e4 := eps_mul_inv (l := l) (φ : G)
      have e5 : (algebraMap ℚ_[l] (Ql l) (lam (d P))) ^ n = (normOfPlaceUnder F P : Ql l) ^ (w * n) := by
        rw [← map_pow, ← map_pow, hd P hP ho, map_pow, map_pow, map_natCast, map_natCast]
      simp only [Set.mem_ofPred_eq, InvMemClass.coe_inv]
      rw [e3] at e4
      rw [e2, mul_pow, e5, ← pow_mul, ← mul_pow, mul_comm (normOfPlaceUnder F P : Ql l), e4, one_pow]
  exact fun g hg => all ⟨g, hg⟩

theorem irr_cyc {H : Subgroup G} {rb : Rep 2 (kl l)} (h : Irr H rb) (v : Fin 2 → kl l) (v0 : v ≠ 0) :
    ∃ g ∈ H, ∀ c : kl l, (rb g).val *ᵥ v ≠ c • v := by
  by_contra hn
  simp only [not_exists, not_and, not_forall, not_not] at hn
  have st : ∀ g ∈ H, ∀ u ∈ Submodule.span (kl l) {v}, (rb g).val *ᵥ u ∈ Submodule.span (kl l) {v} := fun g hg u hu => by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hu
    obtain ⟨c, hc⟩ := hn g hg
    rw [Matrix.mulVec_smul, hc]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
  have f1 := finrank_span_singleton (K := kl l) v0
  rcases h _ st with e | e
  · exact v0 (Submodule.span_singleton_eq_bot.1 e)
  · rw [e, finrank_top] at f1
    simp at f1
end TotallyRealModularity.ResidualCompatibleSystem₂.CompatibleSystemResidualIrreducible
end
end
section
open scoped Matrix Pointwise Classical nonZeroDivisors
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder IsQuadraticExtensionFld IsOpenKernelHom)
open EllipticTateModule.BigImagePersistence TotallyRealModularity.G TotallyRealModularity.ResidualCompatibleSystem TotallyRealModularity.ResiduallyIrreducible TotallyRealModularity.ResidualCompatibleSystem₂.CompatibleSystemResidualIrreducible
noncomputable section
namespace TotallyRealModularity.ResidualCompatibleSystem₂.CompatibleSystemAutomorphy
variable {l : ℕ} [Fact l.Prime]

theorem geom_of {w : ℕ} {F M : Fld} {μ : (F →+* M) → Multiset ℤ} {a d : Ideal Zb → M} {B : Finset ℕ}
    {lam : M →+* ℚ_[l]} {r : G → GL (Fin 2) ℤ_[l]} [NumberField F] {n : ℕ} (hn : 0 < n)
    (h : SysAt F M μ a d B lam r) (hd : ∀ P : Ideal Zb, P.IsMaximal → Off B P → d P ^ n = (normOfPlaceUnder F P : M) ^ (w * n))
    (hμ : ∀ τ, ∃ x y : ℤ, 0 ≤ x ∧ x < y ∧ x + y = w ∧ μ τ = {x, y}) (th : (Qb →+* Ql l) → (F →+* M))
    (hth : ∀ j (x : F), j x = algebraMap ℚ_[l] (Ql l) (lam (th j x))) :
    FontaineMazurStatements.IsGeometricOfWeights (w : ℤ) (fun j => μ (th j)) F (repOverIntegralClosure r) := by
  have fdF : FiniteDimensional ℚ F := inferInstance
  refine ⟨by rw [adjoin_eta_dense_ext]; exact h.1, ⟨insert l B, fun P hP off g hg => ?_⟩, fun c hc => ?_,
    ⟨n, hn, fun g hg => ?_⟩, fun P hP hl => ⟨⟨F, le_rfl, fdF, fun j hj => ?_⟩, fun j hj => ?_⟩, fun j => ?_⟩
  · have o1 : Off B P := fun p hp pp => off p (Finset.mem_insert_of_mem hp) pp
    have o2 : (l : Zb) ∉ P := off l (Finset.mem_insert_self _ _) Fact.out
    show Matrix.GeneralLinearGroup.map _ _ = 1
    rw [(h.2.2.1 P hP o1 o2).1 g hg, map_one]
  · rw [adjoin_eta_dense_ext]; exact h.2.1 c hc
  · rw [adjoin_eta_dense_ext, zpow_natCast]; exact det_pow fdF h hd g hg
  · rw [adjoin_eta_dense_ext]; exact (h.2.2.2 P hP hl j hj).1
  · obtain ⟨x, y, -, xy, -, e⟩ := hμ (th j)
    refine ⟨by rw [adjoin_eta_dense_ext]; exact (h.2.2.2 P hP hl j hj).2.1, by
      rw [adjoin_eta_dense_ext]; exact (h.2.2.2 P hP hl j hj).2.2 _ (hth j), ?_, ?_⟩
    · rw [e]; simp [Multiset.nodup_cons, xy.ne]
    · rw [e]; rfl
  · obtain ⟨x, y, -, -, s, e⟩ := hμ (th j)
    rw [e]; simpa using s

theorem compatibleSystem_regularWeights_of_irrW (hF : ResiduallyIrreducible.ResiduallyIrreducibleStatements.FontaineMazurIrredLargePrime) (IW : IrrW) : ResiduallyIrreducible.ResiduallyIrreducibleStatements.CompatibleSystemModularityRegular := by
  obtain ⟨C, hC⟩ := hF
  intro w n F M N _ _ _ _ μ a d B b hcard hμ hn hint hpure hsys σ
  have fdF : FiniteDimensional ℚ F := inferInstance
  have trF : TR F := ⟨fdF, inferInstance⟩
  have sys : ∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]), b < l → SplC l N → ∃ r, SysAt F M μ a d B lam r :=
    fun l _ lam hl sp => hsys l lam hl sp
  obtain ⟨l, fl, lam, hb, sN, sF, irr⟩ := IW w n F M N a d B (max (max b C) 5) trF inferInstance inferInstance hn hint
    (fun P hP off => hpure P hP off) fun l _ lam hl sp => by
      obtain ⟨r, h⟩ := sys l lam (by omega) sp
      obtain ⟨ι₀⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
      exact ⟨r, mem_of h fdF ι₀ hcard hμ⟩
  have hbl : b < l := by omega
  have hCl : C < l := by omega
  have h5 : 5 < l := by omega
  obtain ⟨r, sy⟩ := sys l lam hbl sN
  obtain ⟨ι₀⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  have ir := irr r (mem_of sy fdF ι₀ hcard hμ)
  obtain ⟨θ, hθ⟩ := AutomorphicRepresentationsGL.aut_ext (ι₀.toRingHom.comp ((algebraMap ℚ_[l] (Ql l)).comp lam)) σ
  choose th hth using fun j : Qb →+* Ql l => tau_of hcard ι₀ lam (j.comp (algebraMap F Qb))
  have geom := geom_of hn sy (fun P hP off => (hpure P hP off).1) hμ th hth
  have rk : 4 < F.relfinrank (F ⊔ cyc l) := by
    rw [AutomorphyLifting.LiftingArbitraryWeights.rel_eq]
    have := TotallyRealModularity.FontaineLaffaille.c.sub_one_le_relIndex_cyclotomic_of_unramified (l := l) (K := F) (TotallyRealModularity.Pg.unramIn_of_SplC sF)
    omega
  obtain ⟨φ, cusp, inf, B', hB'⟩ := hC l (w : ℤ) (fun j => μ (th j)) F (ι₀.trans θ) (repOverIntegralClosure r) hCl rk geom (irr_cyc ir)
  have ea : ∀ x : M, (ι₀.trans θ).toRingHom (algebraMap ℚ_[l] (Ql l) (lam x)) = σ x := hθ
  refine ⟨φ, cusp, fun τ => ?_, insert l (B' ∪ B), fun P v hP off hv => ?_⟩
  · obtain ⟨j, hj⟩ := ext_of ι₀ ((algebraMap ℚ_[l] (Ql l)).comp (lam.comp τ))
    have e : th j = τ := RingHom.ext fun x => lam.injective ((algebraMap ℚ_[l] (Ql l)).injective
      (((hth j x).symm.trans (hj x))))
    have e2 : (ι₀.trans θ).toRingHom.comp (j.comp (algebraMap F Qb)) = σ.comp τ :=
      RingHom.ext fun x => (congrArg _ (hj x)).trans (ea _)
    have h0 := inf j
    simp only [e, e2, Int.cast_natCast] at h0
    exact h0
  have oB' : Off B' P := fun p hp pp => off p (by simp [hp]) pp
  have oB : Off B P := fun p hp pp => off p (by simp [hp]) pp
  have hl : (l : Zb) ∉ P := off l (Finset.mem_insert_self _ _) fl.out
  obtain ⟨A, sat, hcp⟩ := hB' P v hP oB' hv
  obtain ⟨α, β, rfl⟩ := Multiset.card_eq_two.1 sat.1
  refine ⟨α, β, sat, ?_⟩
  obtain ⟨s, hs⟩ := EllipticTateModule.ine.2.2.1 F P fdF hP
  have c := hcp s hs
  have et : (AutomorphyLifting.LiftingStatements.gen (repOverIntegralClosure r) s⁻¹).val.trace = algebraMap ℚ_[l] (Ql l) (lam (a P)) := by
    rw [adjoin_eta_dense_ext]; exact ((sy.2.2.1 P hP oB hl).2 s hs).1
  have ed : (AutomorphyLifting.LiftingStatements.gen (repOverIntegralClosure r) s⁻¹).val.det = algebraMap ℚ_[l] (Ql l) (lam (d P)) := by
    rw [adjoin_eta_dense_ext]; exact ((sy.2.2.1 P hP oB hl).2 s hs).2
  have qe : RamanujanSelberg.q v = (normOfPlaceUnder F P : ℝ) := by
    show ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) = _
    rw [hv]; rfl
  have hs2 : ((Real.sqrt (RamanujanSelberg.q v) : ℝ) : ℂ) ^ 2 = (normOfPlaceUnder F P : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by rw [qe]; positivity), qe]; simp
  have qc : ((RamanujanSelberg.q v : ℝ) : ℂ) = (normOfPlaceUnder F P : ℂ) := by rw [qe]; simp
  rw [Matrix.charpoly_fin_two, et, ed] at c
  rw [qc]
  generalize ((Real.sqrt (RamanujanSelberg.q v) : ℝ) : ℂ) = t at c hs2 ⊢
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, ea] at c
  have e0 := congrArg (Polynomial.eval 0) c
  have e1 := congrArg (Polynomial.eval 1) c
  simp at e0 e1
  have Q2 : (t ^ w) ^ 2 = (normOfPlaceUnder F P : ℂ) ^ w := by rw [← pow_mul, mul_comm, pow_mul, hs2]
  refine ⟨?_, ?_⟩
  · linear_combination e1 - e0
  · rw [← Q2]; linear_combination -e0
end TotallyRealModularity.ResidualCompatibleSystem₂.CompatibleSystemAutomorphy

namespace TotallyRealModularity
theorem sysWOf : ResiduallyIrreducible.SysWOf := ResidualCompatibleSystem₂.CompatibleSystemAutomorphy.compatibleSystem_regularWeights_of_irrW
end TotallyRealModularity
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Filter IsLocalRing
open TotallyRealModularity.Se TotallyRealModularity.H.a TotallyRealModularity.H.s TotallyRealModularity.H.z TotallyRealModularity.H.qh
open EllipticTateModule (IsOpenKernelHom)
open HilbertGaloisRepresentation.ContragredientRepresentation (invTranspose₂)
noncomputable section
namespace TotallyRealModularity.IrreducibleLiftMain.RegularWeightTransfer
open TotallyRealModularity.G (PotCrystallineRegularWeightRep)
open TotallyRealModularity.Q (IsPrimeToLOrderCharacter eQ)
variable {p : ℕ} [Fact p.Prime]

theorem potCrystallineRegularWeightRep_of_finite_inertia {k : Fld} {R : Rep 2 (Ol p)} {w : G → (Ol p)ˣ} (tk : TR k) (tw : IsPrimeToLOrderCharacter (Gal k) w)
    (ev : ∀ c ∈ Gal k, PolarisedDeformation.GreenbergWilesCohomology.Conj c → w c = 1) (tg : TotallyRealModularity.G.PotCrystallineOddWeightRep 1 0 k R)
    (dR : ∀ g ∈ Gal k, eQ w g * (gen R g).val.det = 1) : PotCrystallineRegularWeightRep 1 (PolarisedDeformation.eta p 2) k R := by
  obtain ⟨n, pn, wn0⟩ := tw.ord
  have n0 : 0 < n := Nat.pos_of_ne_zero fun e => pn (e ▸ dvd_zero p)
  have wn : ∀ g ∈ Gal k, (((w g : Ol p) : Ql p)) ^ n = 1 := fun g hg => by
    have := congrArg (fun u : (Ol p)ˣ => ((u : Ol p) : Ql p)) (wn0 g hg)
    simpa using this
  have e : PolarisedDeformation.eta p 2 = fun _ => (Multiset.range 2).map fun j : ℕ => ((0 : ℤ) + ((1 : ℕ) : ℤ) * (j : ℤ)) := by
    funext _
    simp [PolarisedDeformation.eta]
    exact Multiset.cons_swap 0 1 0
  refine ⟨tg.rep, tg.ae, fun c hc => ?_, ⟨n, n0, fun g hg => ?_⟩, fun j => ⟨0, 1, by norm_num, by norm_num, hodgeTateWeights_two j⟩,
    fun P m lP => ?_⟩
  · have cc : PolarisedDeformation.GreenbergWilesCohomology.Conj c := hc
    have ck := PolarisedDeformation.hf.tr_conj tk cc
    have t := dR c ck
    have e1 : eQ w c = eps p c * (((w c : (Ol p)ˣ) : Ol p) : Ql p) := rfl
    rw [e1, ev c ck cc, AutomorphicRepresentationsGL.La.cyclotomic_complexConjugation cc] at t
    simp only [Units.val_one, OneMemClass.coe_one, mul_one] at t
    linear_combination -t
  · have t := dR g hg
    have e1 : (gen R g).val.det * eps p g * (((w g : (Ol p)ˣ) : Ol p) : Ql p) = eQ w g * (gen R g).val.det := by
      show _ = eps p g * (((w g : (Ol p)ˣ) : Ol p) : Ql p) * _
      ring
    calc ((gen R g).val.det * eps p g ^ (1 : ℤ)) ^ n
        = ((gen R g).val.det * eps p g) ^ n * (((w g : (Ol p)ˣ) : Ol p) : Ql p) ^ n := by rw [wn g hg, mul_one, zpow_one]
      _ = 1 := by rw [← mul_pow, e1, t, one_pow]
  · exact ⟨(tg.pcr P m lP).1, e ▸ (tg.pcr P m lP).2⟩
end TotallyRealModularity.IrreducibleLiftMain.RegularWeightTransfer
namespace TotallyRealModularity

theorem totallyRealIrreducibleLiftingOf_holds : ResiduallyIrreducible.TotallyRealIrreducibleLiftingOf := IrreducibleLiftMain.IrreducibleResidualLift.lift_main

theorem serreAnyIOf : ResiduallyIrreducible.SerreAnyIOf := by
  intro lf fm _ ft i2 mx F _ _ _ p _ r ι l24 lo od ns ta
  obtain ⟨k, σ, τ, e, M⟩ := mx F
  have : NumberField k := NumberField.of_ringEquiv F k σ.symm
  have : IsTotallyReal k := IsTotallyReal.ofRingEquiv σ.symm
  have fd : FiniteDimensional ℚ k := inferInstance
  have tk : TR k := ⟨fd, inferInstance⟩
  have fq := fz_dual (TotallyRealModularity.Se.fz_of M r lo)
  have qc : ∀ c ∈ Gal k, PolarisedDeformation.GreenbergWilesCohomology.Conj c → (invTranspose₂ (r (e c))).val.det = -1 := fun c hc cc => by
    have := det_mul_det_invTranspose (r (e c))
    rw [det_complexConj_eq_neg_one M od hc cc] at this
    linear_combination -this
  have ir := DualIrreducibility.irr_dual M r ns
  have oi : ResiduallyIrreducible.IsOddCyclotomicIrreducible k (fun g => invTranspose₂ (r (e g))) := ⟨fq, fun c cc => qc c (PolarisedDeformation.hf.tr_conj tk cc) cc, ir⟩
  obtain ⟨w, tch, ev, de⟩ := ex_w fq qc
  obtain ⟨R, tg, dR, rd⟩ := lf p w k _ l24 tk oi tch ev de fun P hP hp => tame_dual M hP hp fun v hv => ta v hv
  obtain ⟨π₀, at'⟩ := fm p 1 k ι _ R l24 tk (IrreducibleLiftMain.RegularWeightTransfer.potCrystallineRegularWeightRep_of_finite_inertia tk tch ev tg dR) tg.fin fun V hV => ir V fun g hg u hu => by
    have := hV g hg u hu
    rwa [rd g hg.1] at this
  obtain ⟨π, wu, B, hB⟩ := modular_of_attached at'
  have w2 : QuaternionJacquetLanglands.IsWeightTwo π := (i2 k π wu.1).2 fun t => by
    rw [wu.2.1 t]
    exact archimedeanParameter_two_one
  obtain ⟨φ, hφ, hF⟩ := ft F k σ π w2
  refine ⟨φ, hφ, (eig_int M hF hB).mono fun v ⟨c, hc, hΦ⟩ => ⟨c, hc, fun Φ => ?_⟩⟩
  have t := res_dual M r rd Φ.σ
  have e1 : c = (R (Tm M Φ.σ)⁻¹).val.trace := Subtype.ext ((hΦ Φ).trans (tr_gen _ _))
  rw [e1]
  exact t
end TotallyRealModularity
end
end
section
namespace TotallyRealModularity.ResiduallyIrreducible.IrreducibleAssembly
open TotallyRealModularity.G
theorem adqIr : IrreducibleImpliesAdequate := TotallyRealModularity.adqIrOf TotallyRealModularity.dicksonContainsSL2_holds D.largeImageCriterion_holds DworkFamily.F.adequate_of_irreducible_of_coprime_order
theorem baseEx : BaseEx := TotallyRealModularity.baseExOf TotallyRealModularity.sqrtX D.existsCoprimeModulusOfOrder_holds
theorem residualPotentialAutomorphyDisjoint_of_curve (c : CurveFrobeniusGenerating) : ResidualPotentialAutomorphyDisjoint := TotallyRealModularity.potAutomorphyDisjointImplication_holds DworkFamily.G.fam₂ D.mon D.dworkFibreDeterminant_holds c (D.wtOf DworkFamily.Z.stk)
  (D.seedOf DworkFamily.Z.stk LocalLanglandsCorrespondence.Top.theoremC cc) (D.prime_switch_implication galGL (D.residual_automorphy_implication bcX (cuspCMOf chebotarevDegreeOne_holds) qCh BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂))
  (D.liftingStepReduction_holds unramifiedLiftingStep_holds (iwahoriLevelBaseChange_holds CyclicBaseChange.tb0) splitAbsorbingFieldTower_holds RankTwoModularityLifting.uni)
theorem fontaineMazur_residually_irreducible_aux_of_curve (c : CurveFrobeniusGenerating) : FontaineMazurIrreducibleFiniteInertia ∧ FontaineMazurIrreducibleAnyRamification := fontaineMazurIrreducibleImplication_holds (AutomorphyLifting.X.lifting_any_weight_cm_field (UnitaryTraceFormula.spec_of TwistedTraceFormula.spec)) (AutomorphyLifting.X.lifting_monodromy_cm_field (UnitaryTraceFormula.spec_of TwistedTraceFormula.spec))
  AutomorphyLifting.E.at' (thXOfUnitaryTwistingCharacter_holds existsUnitaryTwistingCharacter_holds) egW solubleDescentRegularWeight_holds adqIr baseEx (residualPotentialAutomorphyDisjoint_of_curve c) TotallyRealModularity.twBack
theorem liftI_of_blochKato_of_kummer (c : CurveFrobeniusGenerating) (bk : Q.BlochKatoExponential) (kh : Q.KummerLocalCohomologyValuation) : GlobalLiftOddIrreducible := TotallyRealModularity.liftIOf Q.khareWintenbergerFixedDet_holds Q.famSMain Q.famWMain Q.ptLMain (Q.ptTOf2 bk kh)
  Q.locVMain Q.finCMain adqIr baseEx (residualPotentialAutomorphyDisjoint_of_curve c)
theorem fontaineMazur_residually_irreducible_of_curve (c : CurveFrobeniusGenerating) : ResiduallyIrreducibleStatements.FontaineMazurIrredFiniteInertia ∧ ResiduallyIrreducibleStatements.FontaineMazurIrredLargePrime := TotallyRealModularity.fontaineMazurIrreducibleTransfer_holds (fontaineMazur_residually_irreducible_aux_of_curve c).1 (fontaineMazur_residually_irreducible_aux_of_curve c).2 RamanujanSelberg.up
theorem serreIrr (c : CurveFrobeniusGenerating) (bk : Q.BlochKatoExponential) (kh : Q.KummerLocalCohomologyValuation) : ResiduallyIrreducibleStatements.SerreIrr := TotallyRealModularity.serreIOf (liftI_of_blochKato_of_kummer c bk kh) (fontaineMazur_residually_irreducible_aux_of_curve c).2 SerreNebentypus.nebentypusFormOfModel_holds weightTwoIffInfinitesimalCharacter_holds mdlEx
theorem compatibleSystem_regularWeights_of_frobeniusGenerating (c : CurveFrobeniusGenerating) : ResiduallyIrreducibleStatements.CompatibleSystemModularityRegular := TotallyRealModularity.sysWOf (fontaineMazur_residually_irreducible_of_curve c).2 (TotallyRealModularity.irrWOf inU)
theorem curveFrobeniusGenerating_holds : CurveFrobeniusGenerating := TotallyRealModularity.curveFrobeniusGeneratingImplication_holds MoretBaillyTheory.moretBaillyTotallyReal_holds D.hi D.dworkFibreDeterminant_holds chebotarevDegreeOne_holds
end TotallyRealModularity.ResiduallyIrreducible.IrreducibleAssembly
end
section
namespace TotallyRealModularity.ResiduallyIrreducible
theorem fontaineMazur_residually_irreducible : ResiduallyIrreducibleStatements.FontaineMazurIrredFiniteInertia ∧ ResiduallyIrreducibleStatements.FontaineMazurIrredLargePrime := IrreducibleAssembly.fontaineMazur_residually_irreducible_of_curve IrreducibleAssembly.curveFrobeniusGenerating_holds
theorem compatibleSystem_regularWeights : ResiduallyIrreducibleStatements.CompatibleSystemModularityRegular := IrreducibleAssembly.compatibleSystem_regularWeights_of_frobeniusGenerating IrreducibleAssembly.curveFrobeniusGenerating_holds
theorem serreIrr_of (kh : Q.KummerLocalCohomologyValuation) : ResiduallyIrreducibleStatements.SerreIrr := IrreducibleAssembly.serreIrr IrreducibleAssembly.curveFrobeniusGenerating_holds Q.blochKatoExponential_holds kh
theorem serreIrrAny_of (kh : Q.KummerLocalCohomologyValuation) : ResiduallyIrreducibleStatements.SerreIrrAny :=
  TotallyRealModularity.serreAnyIOf (TotallyRealModularity.totallyRealIrreducibleLiftingOf_holds Q.khareWintenbergerFixedDet_holds Q.famSMain Q.famWMain Q.ptLMain (Q.ptTOf2 Q.blochKatoExponential_holds kh) (Q.localPointsFiniteInertiaImplication_holds TotallyRealModularity.minEx)
    Q.finCMain IrreducibleAssembly.adqIr IrreducibleAssembly.baseEx (IrreducibleAssembly.residualPotentialAutomorphyDisjoint_of_curve IrreducibleAssembly.curveFrobeniusGenerating_holds)) (IrreducibleAssembly.fontaineMazur_residually_irreducible_aux_of_curve IrreducibleAssembly.curveFrobeniusGenerating_holds).1 TotallyRealModularity.twBack SerreNebentypus.nebentypusFormOfModel_holds weightTwoIffInfinitesimalCharacter_holds mdlEx
theorem serreIrrB_of (kh : Q.KummerLocalCohomologyValuation) : SerreParallelWeightTwo.SerreIrr :=
  serreIrr_of_eigenIntegral (serreIrr_of kh) GT.main (TotallyRealModularity.eigenIntegral HilbertGaloisRepresentation.brA QuaternionJacquetLanglands.U.totallyRealBaseChangeCuspidal_holds QuaternionJacquetLanglands.ji)
end TotallyRealModularity.ResiduallyIrreducible
end
section
namespace TotallyRealModularity.ResiduallyIrreducible
theorem serreIrr : ResiduallyIrreducibleStatements.SerreIrr := serreIrr_of Q.kummerLocalCohomologyValuation_holds
theorem serreIrrB : SerreParallelWeightTwo.SerreIrr := serreIrrB_of Q.kummerLocalCohomologyValuation_holds
theorem serreIrrAny : ResiduallyIrreducibleStatements.SerreIrrAny := serreIrrAny_of Q.kummerLocalCohomologyValuation_holds
theorem topIrr : (ResiduallyIrreducibleStatements.FontaineMazurIrredFiniteInertia ∧ ResiduallyIrreducibleStatements.FontaineMazurIrredLargePrime) ∧ ResiduallyIrreducibleStatements.CompatibleSystemModularityRegular ∧ ResiduallyIrreducibleStatements.SerreIrr ∧ ResiduallyIrreducibleStatements.SerreIrrAny ∧ SerreParallelWeightTwo.SerreIrr :=
  ⟨fontaineMazur_residually_irreducible, compatibleSystem_regularWeights, serreIrr, serreIrrAny, serreIrrB⟩
end TotallyRealModularity.ResiduallyIrreducible
end
