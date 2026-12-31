import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.DicksonUnipotent
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.TwistFrobeniusPolynomials
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial IsDedekindDomain
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.D.b
variable {l : ℕ} [Fact l.Prime]

theorem fin_im {F : Fld} (fF : FiniteDimensional ℚ F) {ρ : Rep 2 (kl l)} (z : IsOpenKernelHom (Gal F) ρ) : (ρ '' (Gal F : Set G)).Finite := by
  obtain ⟨hh, N, fN, hN⟩ := z
  have cK : IsCompact (Gal F : Set G) := by
    unfold CharactersWithLocalConditions.Gal; exact (IntermediateField.fixingSubgroup_isClosed F).isCompact
  obtain ⟨t, ht, hc⟩ := cK.elim_nhds_subcover (fun x => {y | x⁻¹ * y ∈ Gal N}) fun x _ => by
    have : ContinuousAt (fun y : G => x⁻¹ * y) x := (continuous_const.mul continuous_id).continuousAt
    exact this.preimage_mem_nhds (by rw [inv_mul_cancel]; exact Gal_nhds N fN)
  refine (t.finite_toSet.image ρ).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 (hc hy)
  refine ⟨x, hx, ?_⟩
  have hxF := ht x hx
  have e : y = x * (x⁻¹ * y) := by group
  have m : x⁻¹ * y ∈ Gal F := mul_mem (inv_mem hxF) hy
  rw [e, hh x hxF _ m, hN _ ⟨m, hyx⟩, mul_one]

theorem fz_red {F : Fld} {R : Rep 2 (Ol l)} (hc : IsRep (Gal F) R) : IsOpenKernelHom (Gal F) (red R) := by
  refine ⟨hc.1.red, ?_⟩
  obtain ⟨N, fN, near⟩ := Pg.near_of hc
  refine ⟨N, fN, fun g hg => Units.ext ?_⟩
  ext i j
  have e0 : ((((R g).val i j - (1 : Matrix (Fin 2) (Fin 2) (Ol l)) i j : Ol l)) : Ql l) =
      ((gen R g).val - 1) i j := by
    by_cases h : i = j
    · subst h; simp [gen]
    · simp [gen, h]
  have := res_zero (x := (R g).val i j - (1 : Matrix (Fin 2) (Fin 2) (Ol l)) i j)
    (by rw [e0]; exact (near g hg i j).trans_lt norm_natCast_lt_one_and_ne_zero.1)
  rw [map_sub, sub_eq_zero] at this
  refine this.trans ?_
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem auxiliaryCharacterExistence_red_twist (lg : LargeImageCriterion) (hl : 7 ≤ l) {F : Fld} (fF : FiniteDimensional ℚ F) {r : Rep 2 (Ol l)} (hr : IsRep (Gal F) r) (c : ℤ)
    {Y : GL (Fin 2) (kl l)} (hc : IsRep (Gal F) (TensorProductLifting.tw r (ResidualTwistData.th l c)))
    (h2 : ∀ s : GL (Fin 2) (kl l), s.val.det = 1 → (∀ i j, s.val i j ∈ (⊥ : Subfield (kl l))) →
      ∃ g ∈ Gal F, Y⁻¹ * red r g * Y = s) : ∃ k₀ Y', G.LargeResidualData G.cT F (red (TensorProductLifting.tw r (ResidualTwistData.th l c))) k₀ Y' := by
  have z := fz_red hc
  obtain ⟨k₀, Y', h⟩ := lg l (Gal F) _ Y hl z.1 (fin_im fF z) fun s h1 h3 => by
    obtain ⟨g, hg, e1, e2⟩ := ResidualTwistData.sl_lift (by omega) hr.1.red (ResidualTwistData.isHom_tb c _) Y h2 s h1 h3
    refine ⟨g, hg, ?_⟩
    have e : red (TensorProductLifting.tw r (ResidualTwistData.th l c)) g = red r g := Units.ext (by
      rw [ResidualTwistData.red_tw, e1, Units.val_one, one_smul])
    rw [e, e2]
  exact ⟨k₀, Y', z, h, fun _ _ => trivial⟩
end TotallyRealModularity.D.b
namespace TotallyRealModularity.D

theorem fontaineMazur_any_residue_field_of_oddWeight (h : G.FontaineMazurOddWeight 24 G.cT) (lg : LargeImageCriterion) (u : RamanujanSelberg.Up) : G.FontaineMazurStatements.FontaineMazurAnyResidueField := by
  intro p n _ F _ _ ι r h24 hodd hnd g ⟨Y, y2⟩
  obtain ⟨m, rfl⟩ := hodd
  obtain ⟨hr, tg⟩ := ResidualTwistData.potCrystallineOddWeightRep_twist_of_geom g
  obtain ⟨k₀, Y', rs⟩ := b.auxiliaryCharacterExistence_red_twist (c := (m : ℤ)) lg (by omega) inferInstance hr (ResidualTwistData.rep_t hr _) y2
  obtain ⟨π, ⟨hU, hA, -⟩, B, hB⟩ := h p (2 * m + 1) (-(m : ℤ)) F ι _ k₀ Y' h24 ⟨inferInstance, inferInstance⟩
    ⟨m, rfl⟩ hnd (by push_cast; ring) tg rs
  obtain ⟨⟨m', hm, φ, hφ⟩, e, fs, fi⟩ := u F ⟨⟨2, π⟩, two_pos, hU⟩
  obtain rfl : m' = 2 := e
  have fs' : ∀ v : AutomorphicTensorProduct.Pl F, (π.loc v).Sph → RamanujanSelberg.Sat v φ (AutomorphicTensorProduct.sat (π.loc v)) := fs
  refine ⟨φ, hφ, fun τ => ?_, insert p B, fun P v hP ho hv => ?_⟩
  · have := fi τ
    rw [show π.inf τ = PolarisedDeformation.apM 2 (2 * m + 1) from hA τ, ResidualTwistData.apM_two] at this
    exact this
  · obtain ⟨⟨_, s⟩, hf⟩ := hB P hP fun q hq => ho q (Finset.mem_insert_of_mem hq)
    have e : (PolarisedDeformation.pt F P hP).v = v := HeightOneSpectrum.ext hv.symm
    have q := DworkFamily.SatakeParameterLemmas.q_eq hv
    simp only [q]
    subst e
    refine ⟨_, fs' _ s, fun x hx => ?_⟩
    exact ResidualTwistData.frob_of ι m hP (ho p (Finset.mem_insert_self _ _) Fact.out) hx (hf.2 x hx)
end TotallyRealModularity.D
