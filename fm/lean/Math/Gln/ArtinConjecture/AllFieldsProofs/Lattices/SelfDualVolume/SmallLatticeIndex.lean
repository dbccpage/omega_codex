import Gln.ArtinConjecture.AllFieldsProofs.Lattices.SelfDualVolume.DeterminantDiscriminant
import Gln.ArtinConjecture.AllFieldsProofs.Adeles.SubfieldCoordinates.CoordinateInverse
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.KatzMeasure.HaarModulus
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open ArtinSoluble.Z.K (idem psi)
open ArtinSoluble.Z.K.Ad
open ArtinSoluble.X.Katz ArtinSoluble.X.Katz.MatrixCoordinates₂
open ArtinSoluble.C.Zeta.Flip.ThetaClass (HaarVolumes.ab HaarVolumes.ball HaarVolumes.dif)
open scoped Classical
namespace ArtinAllFieldsLemmas.SelfDualVolumeWittUnit
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K : Type} [Field K] [NumberField K] (V : Finset (RamanujanSelberg.Pl K))

def scal : ArtinGalois.Z.FiniteAdeles₈ K →+ SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K) := .mk' (fun a => .of fun _ _ => a) fun _ _ => rfl

theorem scal_entry (u : SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K)) : scal (u 0 0) = u := by
  ext i j : 2; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl

theorem continuous_scal : Continuous (scal (K := K)) :=
  continuous_pi fun _ => continuous_pi fun _ => continuous_id

def bd (m : ℕ) (w : RamanujanSelberg.Pl K) : WithZero (Multiplicative ℤ) := if w ∈ V then w.valuation K m else 1

def small (m : ℕ) : AddSubgroup (SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K)) where
  carrier := {u | ∀ w, val w (u 0 0) ≤ bd V m w}
  zero_mem' w := by simp
  add_mem' {a b} ha hb w := (Valuation.map_add _ _ _).trans (max_le (ha w) (hb w))
  neg_mem' {a} ha w := by
    rw [Matrix.neg_apply, Valuation.map_neg]; exact ha w

theorem bd_le (m : ℕ) (w : RamanujanSelberg.Pl K) : bd V m w ≤ 1 := by
  unfold bd; split_ifs
  · simpa using w.valuation_le_one (K := K) (m : 𝓞 K)
  · exact le_rfl

theorem mem_lat {u : SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K)} : u ∈ AdelicMatrixHaarIntegral.lat K 1 ↔ ∀ w, val w (u 0 0) ≤ 1 :=
  ⟨fun h => h 0 0, fun h i j => by rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact h⟩

theorem small_le (m : ℕ) : small V m ≤ AdelicMatrixHaarIntegral.lat K 1 := fun _ h => mem_lat.2 fun w => (h w).trans (bd_le V m w)

theorem small_open {m : ℕ} (m0 : m ≠ 0) : IsOpen (small V m : Set (SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K))) := by
  have e : (small V m : Set (SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K))) = (fun u => u 0 0) ⁻¹'
      ((integralFiniteAdeles₈ K : Set (ArtinGalois.Z.FiniteAdeles₈ K)) ∩ ⋂ w ∈ V, {a | val w a ≤ w.valuation K m}) := by
    ext u
    simp only [mem_preimage, mem_inter_iff, mem_iInter, mem_ofPred_eq, SetLike.mem_coe]
    refine ⟨fun h => ⟨fun w => (h w).trans (bd_le V m w), fun w hw => (h w).trans_eq (if_pos hw)⟩, fun h w => ?_⟩
    unfold bd; split_ifs with hw
    exacts [h.2 w hw, h.1 w]
  rw [e]
  refine (isOpen_integral_finiteAdeles₂.inter (isOpen_biInter_finset fun w _ => ?_)).preimage (continuous_apply_apply 0 0)
  exact (isClopen_v w (Nat.cast_ne_zero.2 m0)).2.preimage (continuous_ev w)

def emb : K →+ SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K) :=
  scal.comp ((AddMonoidHom.mulLeft (idem (V : Set (RamanujanSelberg.Pl K)))).comp (algebraMap K (ArtinGalois.Z.FiniteAdeles₈ K)).toAddMonoidHom)

theorem emb_apply (y : K) : emb V y 0 0 = idem (V : Set (RamanujanSelberg.Pl K)) * algebraMap K _ y := rfl

theorem val_emb (w : RamanujanSelberg.Pl K) (y : K) : val w (emb V y 0 0) = if w ∈ V then w.valuation K y else 0 := by
  rw [emb_apply, map_mul, val_alg, val_eq, ev_idem]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (Finset.mem_coe.1 h1) h2
  · exact absurd (Finset.mem_coe.2 h2) h1
  · simp

theorem comap_small (m : ℕ) : (small V m).comap (emb V) = HaarVolumes.ball V (m : K) := by
  ext y
  rw [AddSubgroup.mem_comap, ArtinSoluble.C.Zeta.Flip.ThetaClass.HaarVolumes.mem_ball]
  refine ⟨fun h w hw => ?_, fun h w => ?_⟩
  · have := h w; rwa [val_emb, if_pos hw, bd, if_pos hw] at this
  · rw [val_emb]; unfold bd; split_ifs with hw
    exacts [h w hw, zero_le]

theorem comap_lat : (AdelicMatrixHaarIntegral.lat K 1).comap (emb V) = HaarVolumes.ball V (1 : K) := by
  ext y
  refine (mem_lat (K := K)).trans ⟨fun h w hw => ?_, fun h w => ?_⟩
  · have := h w; rw [val_emb, if_pos hw] at this; simpa using this
  · rw [val_emb]; split_ifs with hw
    · simpa using h w hw
    · exact zero_le

theorem relIndex_small {m : ℕ} (m0 : m ≠ 0) (H : AddSubgroup (SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K))) (le : small V m ≤ H)
    (int : ∀ u ∈ H, ∀ w ∉ V, val w (u 0 0) ≤ 1) :
    (small V m).relIndex H = (HaarVolumes.ball V (m : K)).relIndex (H.comap (emb V)) := by
  have e : H = (H.comap (emb V)).map (emb V) ⊔ small V m := by
    refine le_antisymm (fun u hu => ?_) (sup_le (AddSubgroup.map_comap_le _ _) le)
    obtain ⟨y, hy⟩ : ∃ y : K, ∀ w ∈ V, val w (u 0 0 - algebraMap K _ y) ≤ w.valuation K m := by
      have o : IsOpen (⋂ w ∈ V, {a : ArtinGalois.Z.FiniteAdeles₈ K | val w (u 0 0 - a) ≤ w.valuation K m}) :=
        isOpen_biInter_finset fun w _ => (isClopen_v w (Nat.cast_ne_zero.2 m0)).2.preimage
          ((continuous_ev w).comp (continuous_sub_left (u 0 0)))
      obtain ⟨y, hy⟩ := denseRange_algebraMap.exists_mem_open o ⟨u 0 0, by simp⟩
      exact ⟨y, by simpa using hy⟩
    have d : u - emb V y ∈ small V m := fun w => by
      rw [Matrix.sub_apply]; unfold bd
      split_ifs with hw
      · refine le_of_eq_of_le ?_ (hy w hw)
        simp only [val_eq, map_sub, emb_apply, map_mul, ev_idem, Finset.mem_coe, hw, if_true, one_mul]
      · exact (Valuation.map_sub_le _ (int u hu w hw) (by rw [val_emb, if_neg hw]; exact zero_le))
    have m1 : emb V y ∈ H := by simpa using H.sub_mem hu (le d)
    rw [← add_sub_cancel (emb V y) u]
    exact AddSubgroup.add_mem_sup ⟨y, m1, rfl⟩ d
  conv_lhs => rw [e]
  rw [AddSubgroup.relIndex_sup_right, ← AddSubgroup.relIndex_comap, comap_small]

theorem finsum_coset {A : Type} [AddCommGroup A] (Λ H : AddSubgroup A) (le : Λ ≤ H) (fin : Λ.relIndex H ≠ 0) :
    ∑ᶠ q : A ⧸ Λ, (H : Set A).indicator (1 : A → ℂ) q.out = (Λ.relIndex H : ℂ) := by
  have out (q : A ⧸ Λ) : q.out ∈ H ↔ q ∈ H.map (QuotientAddGroup.mk' Λ) := by
    refine ⟨fun a => ⟨q.out, a, q.out_eq'⟩, fun ⟨x, a, e⟩ => ?_⟩
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_out_eq_add Λ x
    rw [← e]; exact hy ▸ H.add_mem a (le y.2)
  have card : Nat.card (H.map (QuotientAddGroup.mk' Λ)) = Λ.relIndex H := by
    rw [← AddSubgroup.relIndex_bot_left, ← AddSubgroup.relIndex_comap, AddMonoidHom.comap_bot, QuotientAddGroup.ker_mk']
  have f0 : Finite (H.map (QuotientAddGroup.mk' Λ)) := Nat.finite_of_card_ne_zero (card.trans_ne fin)
  have fs : ((H.map (QuotientAddGroup.mk' Λ) : AddSubgroup (A ⧸ Λ)) : Set (A ⧸ Λ)).Finite := Set.toFinite _
  rw [finsum_eq_sum_of_support_subset _ (s := fs.toFinset) fun q hq => fs.mem_toFinset.2 ((out q).1 (Set.mem_of_indicator_ne_zero hq)),
    Finset.sum_congr rfl fun q hq => (Set.indicator_of_mem ((out q).2 (fs.mem_toFinset.1 hq)) _ : _ = (1 : A → ℂ) q.out)]
  rw [← card, show Nat.card (H.map (QuotientAddGroup.mk' Λ)) = fs.toFinset.card from Nat.card_eq_card_finite_toFinset fs, Finset.sum_const]
  exact nsmul_one _

theorem J_lattice {m : ℕ} (m0 : m ≠ 0) (H : AddSubgroup (SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K))) (le : small V m ≤ H) (fin : (small V m).relIndex H ≠ 0) :
    IsSchwartzBruhat₂ ((H : Set (SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K))).indicator (1 : SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K) → ℂ)) ∧
    ((small V m).relIndex (AdelicMatrixHaarIntegral.lat K 1) : ℂ) * AdelicMatrixHaarIntegral.J ((H : Set (SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K))).indicator 1) = ((small V m).relIndex H : ℂ) := by
  have oH : IsOpen (H : Set (SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K))) := AddSubgroup.isOpen_mono le (small_open V m0)
  have s : IsSchwartzBruhat₂ ((H : Set (SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K))).indicator (1 : SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K) → ℂ)) := by
    refine ⟨(LocallyConstant.charFn ℂ ⟨H.isClosed_of_isOpen oH, oH⟩).2, ?_⟩
    refine HasCompactSupport.intro (AdelicMatrixHaarIntegral.lat_cpt.image (continuous_const_smul
      (algebraMap K (ArtinGalois.Z.FiniteAdeles₈ K) ((((small V m).relIndex H : ℕ) : K)⁻¹)))) fun u nu => Set.indicator_of_notMem (fun hu => nu ?_) _
    refine ⟨((small V m).relIndex H : ℕ) • u, small_le V m ((small V m).nsmul_relIndex_mem hu), ?_⟩
    simp only [← Nat.cast_smul_eq_nsmul (ArtinGalois.Z.FiniteAdeles₈ K), smul_smul]
    rw [← map_natCast (algebraMap K (ArtinGalois.Z.FiniteAdeles₈ K)), ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 fin), map_one, one_smul]
  refine ⟨s, ?_⟩
  rw [AdelicMatrixHaarIntegral.J_spec s _ _ AdelicMatrixHaarIntegral.coe_lat (small_open V m0) (small_le V m) fun x y hy => ?_, finsum_coset _ _ le fin]
  simp only [Set.indicator_apply, SetLike.mem_coe, H.add_mem_cancel_right (le hy), Pi.one_apply]

end ArtinAllFieldsLemmas.SelfDualVolumeWittUnit
