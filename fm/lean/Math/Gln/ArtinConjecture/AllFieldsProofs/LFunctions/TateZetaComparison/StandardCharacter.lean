import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaComparison.StandardCharacterStatement
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KatzMeasures.OrdinaryPlaces
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology ArtinSoluble ArtinSoluble.Z
open scoped Classical
namespace ArtinAllFieldsLemmas.StandardAdditiveCharacterComparison
variable {K : Type} [Field K] [NumberField K] (w : ArtinAllFieldsProofs.Z.FinitePlaceType K)

def emb (x : w.adicCompletion K) : Z.K.Af K :=
  ⟨Function.update (fun _ => 0) w x, by
    filter_upwards [(Set.finite_singleton w).compl_mem_cofinite] with u hu
    simp only [SetLike.mem_coe]
    rw [Function.update_of_ne (by simpa using hu)]
    exact zero_mem _⟩

theorem ev_emb (u : ArtinAllFieldsProofs.Z.FinitePlaceType K) (x : w.adicCompletion K) :
    Z.K.Ad.ev u (emb w x) = Function.update (fun _ => 0) w x u := rfl

theorem ev_emb_ne {u : ArtinAllFieldsProofs.Z.FinitePlaceType K} (h : u ≠ w) (x : w.adicCompletion K) : Z.K.Ad.ev u (emb w x) = 0 := by
  rw [ev_emb, Function.update_of_ne h]

theorem ev_emb_self (x : w.adicCompletion K) : Z.K.Ad.ev w (emb w x) = x := by
  rw [ev_emb, Function.update_self]

theorem emb_add (x y : w.adicCompletion K) : emb w (x + y) = emb w x + emb w y :=
  Z.K.Ad.ev_ext fun u => by
    rcases eq_or_ne u w with rfl | h
    · simp [map_add, ev_emb_self]
    · simp [map_add, ev_emb_ne w h]

theorem emb_zero : emb w 0 = 0 := Z.K.Ad.ev_ext fun u => by
    rcases eq_or_ne u w with rfl | h
    · simp [ev_emb_self]
    · simp [ev_emb_ne w h]

theorem emb_ev (z : Z.K.Af K) : emb w (Z.K.Ad.ev w z) = Z.K.idem {w} * z :=
  Z.K.Ad.ev_ext fun u => by
    rcases eq_or_ne u w with rfl | h
    · simp [ev_emb_self, Z.K.Ad.ev_idem]
    · simp [ev_emb_ne w h, Z.K.Ad.ev_idem, h]

theorem ev_alg (a : K) (u : ArtinAllFieldsProofs.Z.FinitePlaceType K) :
    Z.K.Ad.ev u (algebraMap K (Z.K.Af K) a) = algebraMap K (u.adicCompletion K) a := rfl

theorem emb_mem_ints_of_valuation_le_one {x : w.adicCompletion K} (h : Valued.v x ≤ 1) : emb w x ∈ Z.K.Ad.integralFiniteAdeles₈ K := fun u => by
  rw [Z.K.Ad.val_eq]
  rcases eq_or_ne u w with rfl | e
  · rwa [ev_emb_self]
  · simp [ev_emb_ne w e]

theorem norm_psi (z : Z.K.Af K) : Z.K.psi K z ∈ Submonoid.unitSphere ℂ := by
  obtain ⟨a, ha⟩ := Z.K.Ad.approx z
  rw [← sub_add_cancel z (algebraMap K _ a), AddChar.map_add_eq_mul, Z.K.Katz.psi_eq_one_of_integral ha, one_mul,
    Z.K.Ad.psi_spec.2]
  simp [Submonoid.unitSphere, Z.K.Ad.eQ, Complex.norm_exp]

def localStdAddChar : AddChar (w.adicCompletion K) Circle where
  toFun x := ⟨Z.K.psi K (emb w x), norm_psi _⟩
  map_zero_eq_one' := Subtype.ext (by simp [emb_zero])
  map_add_eq_mul' x y := Subtype.ext (by simp [emb_add, AddChar.map_add_eq_mul]; rfl)

theorem localStdAddChar_continuous : Continuous (localStdAddChar w) := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_)
  have o : IsOpen {y : w.adicCompletion K | Valued.v y ≤ 1} := Valued.isOpen_integer (w.adicCompletion K)
  filter_upwards [(o.preimage (continuous_sub_right x)).mem_nhds (x := x) (by simp)] with y hy
  rw [← sub_add_cancel y x, AddChar.map_add_eq_mul]
  have : localStdAddChar w (y - x) = 1 := Subtype.ext (Z.K.Katz.psi_eq_one_of_integral (emb_mem_ints_of_valuation_le_one w hy))
  rw [this, one_mul]

theorem mem_off {a : K} :
    Z.K.idem ({w}ᶜ : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)) * algebraMap K (Z.K.Af K) a ∈ Z.K.Ad.integralFiniteAdeles₈ K ↔
      ∀ u : ArtinAllFieldsProofs.Z.FinitePlaceType K, u ≠ w → u.valuation K a ≤ 1 :=
  Z.K.Katz.idem_mul_mem.trans (forall_congr' fun u => imp_congr Iff.rfl (by
    rw [Z.K.Ad.val_eq, ev_alg]
    exact Iff.of_eq (congrArg (· ≤ 1) (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' u a))))

theorem isStdPsi_localStdAddChar : IsStdPsi w (localStdAddChar w) := by
  refine ⟨localStdAddChar_continuous w, fun a h => Subtype.ext ?_⟩
  show Z.K.psi K (emb w (algebraMap K _ a)) = _
  rw [← ev_alg, emb_ev]
  have m := (mem_off w).2 h
  have e : algebraMap K (Z.K.Af K) a
      = Z.K.idem ({w}ᶜ : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)) * algebraMap K _ a + Z.K.idem {w} * algebraMap K _ a :=
    Z.K.Ad.ev_ext fun u => by
      rcases eq_or_ne u w with rfl | n
      · simp [Z.K.Ad.ev_idem]
      · simp [Z.K.Ad.ev_idem, n]
  have := congrArg (Z.K.psi K) e
  rw [AddChar.map_add_eq_mul, Z.K.Katz.psi_eq_one_of_integral m, one_mul, Z.K.Ad.psi_spec.2] at this
  rw [← this]
  simp [Z.K.Ad.eQ, Circle.coe_exp]
  rw [← Complex.exp_neg]
  congr 1
  ring

theorem std_unique {ψ : AddChar (w.adicCompletion K) Circle} (h : IsStdPsi w ψ)
    (x : w.adicCompletion K) : ψ x = localStdAddChar w x := by
  have c : Continuous fun z : Z.K.Af K => Z.K.idem ({w}ᶜ : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)) * z := continuous_const.mul continuous_id
  have key := Z.K.Ad.of_dense (Z.K.Ad.denseRange_algebraMap (k := K)) (Z.K.Ad.isOpen_integral_finiteAdeles₂.preimage c)
    (isClosed_eq (h.1.comp (Z.K.Ad.continuous_ev w)) ((localStdAddChar_continuous w).comp (Z.K.Ad.continuous_ev w)))
    (fun a m => (h.2 a ((mem_off w).1 m)).trans ((isStdPsi_localStdAddChar w).2 a ((mem_off w).1 m)).symm) (a := emb w x)
  simpa [ev_emb_self] using key (show Z.K.idem ({w}ᶜ : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)) * emb w x ∈ Z.K.Ad.integralFiniteAdeles₈ K from
    Z.K.Katz.idem_mul_mem.2 fun u hu => by simp [Z.K.Ad.val_eq, ev_emb_ne w hu])

theorem coe_localStdAddChar_eq_psiW (x : w.adicCompletion K) : ((localStdAddChar w x : Circle) : ℂ) = ArtinAllFieldsProofs.Z.localAdditiveCharacter w x := by
  have d : DenseRange (algebraMap K (w.adicCompletion K)) := by
    have s : Function.Surjective (Z.K.Ad.ev w : Z.K.Af K → w.adicCompletion K) := fun y => ⟨_, ev_emb_self w y⟩
    exact s.denseRange.comp Z.K.Ad.denseRange_algebraMap (Z.K.Ad.continuous_ev w)
  have : ((𝓝 x).comap (algebraMap K (w.adicCompletion K))).NeBot :=
    comap_neBot fun t ht => by
      obtain ⟨y, hy, b, rfl⟩ := mem_closure_iff_nhds.1 (d x) t ht
      exact ⟨b, hy⟩
  refine (Tendsto.limUnder_eq ?_).symm
  have := ((continuous_subtype_val.comp (localStdAddChar_continuous w)).tendsto x).comp
    (tendsto_comap (f := algebraMap K (w.adicCompletion K)) (x := 𝓝 x))
  refine this.congr fun y => ?_
  show Z.K.psi K (emb w (algebraMap K _ y)) = _
  rw [← ev_alg, emb_ev]

end ArtinAllFieldsLemmas.StandardAdditiveCharacterComparison

open ArtinAllFieldsLemmas.StandardAdditiveCharacterComparison in
theorem ArtinAllFieldsProofs.Z.G.psiStd_holds : ArtinAllFieldsProofs.Z.G.PsiStd := by
  unfold ArtinAllFieldsProofs.Z.G.PsiStd
  exact fun K _ _ w => ⟨⟨localStdAddChar w, isStdPsi_localStdAddChar w⟩,
    fun ψ h x => (congrArg Subtype.val (std_unique w h x)).trans (coe_localStdAddChar_eq_psiW w x)⟩
