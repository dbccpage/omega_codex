import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Measures.DeepPrimesOneField
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Measures.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Z Place
variable {p : ℕ} [hp : Fact p.Prime] {L : LimitField p} {S : Set (Place p)} {G : ℕ → Subgroup GQ} {S' : ℕ → Set QPlace}

theorem tendsto_ofAbsGaloisRat {v : QPlace} {d : ℕ → GQ} (h : ∀ᶠ m in NatHyperfilter, d m ∈ v.D) :
    Tendsto (fun m => ofAbsGaloisRat p (d m)) NatHyperfilter (𝓝 (ofSeq p d)) := by
  have t := tendsto_ultralimit fun m => ofAbsGaloisRat p (d m)
  rwa [(bijOn_ofQ v).1.injOn (ofSeq_mem_D h) ((ofQ p v).isClosed_D.mem_of_tendsto t (h.mono fun _ => ofAbsGaloisRat_mem_D_ofQ.2))
    ((toAbsGaloisRat_ofSeq d).trans (ulim_eq_of_tendsto ((((map_continuous (toAbsoluteGalois p)).tendsto _).comp t).congr fun _ => toAbsGaloisRat_ofAbsGaloisRat _)))]

theorem eventually_conj_mem (hG : IsFieldSeq L.toSubgroup G) (v : QPlace) (e : ℕ → GQ) :
    ∀ᶠ m in NatHyperfilter, ∀ d ∈ v.D, (e m)⁻¹ * d * e m ∈ G m ↔ (ofSeq p e)⁻¹ * ofAbsGaloisRat p d * ofSeq p e ∈ L.toSubgroup := by
  refine los_eventually_forall fun d hd => ?_
  have t := ((tendsto_ofAbsGaloisRat hd).const_mul (ofSeq p e)⁻¹).mul_const (ofSeq p e)
  have k := hG (e⁻¹ * d * e)
  simp only [map_mul, map_inv] at k
  by_cases h : (ofSeq p e)⁻¹ * ofSeq p d * ofSeq p e ∈ L.toSubgroup
  · filter_upwards [k.1 h, t.eventually_mem (L.isOpen.mem_nhds h)] with m a b using iff_of_true a b
  · filter_upwards [Ultrafilter.eventually_not.2 (k.not.1 h), t.eventually_mem (L.isClosed.compl_mem_nhds h)] with m a b
      using iff_of_false a b

theorem exists_seq_eps (s : ℕ → GQ) : ∃ t, ofSeq p t = ofSeq p s ∧ ∀ m, eps p (ofAbsGaloisRat p (t m)) = eps p (ofSeq p s) := by
  obtain ⟨v, hv⟩ := QPlace.exists_char_eq hp.out
  have E (g : 𝔾 p) : eps p g = Cheb.padicCyclotomicCharacter₂ p (toAbsoluteGalois p g) := rfl
  have T (s : ℕ → GQ) : Tendsto (fun m => Cheb.padicCyclotomicCharacter₂ p (s m)) NatHyperfilter (𝓝 (eps p (ofSeq p s))) := by
    rw [E, toAbsGaloisRat_ofSeq]; exact ((map_continuous _).tendsto _).comp (tendsto_ultralimit s)
  choose τ hτ e using fun m => exists_mem_I_eps_eq (Deep.ofQ_mem_pPlaces.2 hv) (Cheb.padicCyclotomicCharacter₂ p (s m))
  let d m := toAbsoluteGalois p (τ m)
  have k := ofAbsGaloisRat_toGQ_of_mem_decomposition (v := v) (y := ofSeq p d) (ofSeq_mem_D (.of_forall fun m => (bijOn_ofQ v).1.mapsTo (I_le_D _ (hτ m))))
  refine ⟨s * d⁻¹ * fun _ => toAbsoluteGalois p (ofSeq p d), ?_, fun m => ?_⟩
  · rw [map_mul, show ofSeq p (fun _ => toAbsoluteGalois p (ofSeq p d)) = _ from k]; simp
  · simp only [Pi.mul_apply, Pi.inv_apply, map_mul, map_inv, k]
    rw [tendsto_nhds_unique ((T d).congr e) (T s), mul_eq_right, mul_inv_eq_one, E, E, toAbsGaloisRat_ofAbsGaloisRat, toAbsGaloisRat_ofAbsGaloisRat]
    exact (e m).symm

theorem exists_shrinks (hS : IsPrimeSet L S) (φ : L.toSubgroup) (hφ : eps p φ = 1) : ∃ U, Shrinks S φ U := by
  obtain ⟨M, hM⟩ := (countable_unramOutside ((isLevel_pPlaces _).union hS).toIsPrimeSet).exists_eq_range
    ⟨L, le_rfl, fun _ _ => inf_le_right⟩
  have hV (n) : ∃ V : ℕ → Set GQ, (∀ m, IsOpen (V m)) ∧ ∀ t, φ.1⁻¹ * ofSeq p t ∈ (M n).toSubgroup ↔ ∀ᶠ m in NatHyperfilter, t m ∈ V m := by
    obtain ⟨X⟩ := FixedSeq.nonempty (K := M n) (isPrimeSet_empty _)
    obtain ⟨s, hs⟩ := (M n).exists_ofSeq φ
    refine ⟨_, fun m => (FixedSeq.isOpen_comap (X.fixed m)).preimage (continuous_const_mul (s m)⁻¹),
      fun t => Iff.trans ?_ (X.field (s⁻¹ * t))⟩
    rw [← (M n).toSubgroup.mul_mem_cancel_left (y := ofSeq p _) hs]; simp [mul_assoc]
  choose V o hV using hV
  choose s hs using fun n => ((Finset.Iic n).inf M).exists_ofSeq φ
  obtain ⟨j, hj⟩ := Ultra.exists_diag (P := fun n m => ∀ i ∈ Finset.Iic n, s n m ∈ V i m) fun n =>
    (eventually_all_finset _).2 fun i hi => (hV i _).1 (Finset.inf_le (f := M) hi (hs n))
  have ram (g) (h : ∀ n, g ∈ (M n).toSubgroup) : g ∈ ramKer L (pPlaces p ∪ S) := by
    have := ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨_, isClosed_ramKer L (pPlaces p ∪ S)⟩
    refine this.ge (Subgroup.mem_sInf.2 fun N hN => ?_)
    obtain ⟨n, hn⟩ := (Set.ext_iff.1 hM (L ⊓ ⟨N, hN.1⟩)).1 ⟨inf_le_left, fun w hw => le_inf inf_le_right ((I_le_ramKer _ hw).trans hN.2)⟩
    exact (hn ▸ h n : g ∈ (L ⊓ ⟨N, hN.1⟩).toSubgroup).2
  obtain ⟨t, e, ht⟩ := exists_seq_eps (p := p) fun m => s (j m) m
  have mem (n) : φ.1⁻¹ * ofSeq p t ∈ (M n).toSubgroup := e ▸ (hV n _).2 ((hj n).mono fun m h => h.2 n (Finset.mem_Iic.2 h.1))
  have e1 := (ramKer_le_iff (L := epsKer p) ((isLevel_pPlaces _).union hS).stable
    ((isClosed_singleton (x := 1)).preimage (eps p).continuous)).2
      (fun w hw g hg => eps_eq_one_of_mem_I (mt Or.inl hw) hg.1) (ram _ mem)
  refine ⟨fun m => ⋂ n ∈ Finset.Iic m, ⋂ (_ : t m ∈ V n m), V n m,
    fun m => isOpen_biInter_finset fun n _ => isOpen_iInter_of_finite fun _ => o n m,
    .of_forall fun m => ⟨t m, by simp, by simpa [ht, hφ, e] using e1⟩,
    fun u hu => ramKer_mono le_rfl Set.subset_union_right (ram _ fun n => (hV n _).2 ?_)⟩
  filter_upwards [hu, (hV n _).1 (mem n), Nat.hyperfilter_le_atTop (eventually_ge_atTop n)] with m a b c
  exact Set.mem_iInter.1 (Set.mem_iInter₂.1 a n (Finset.mem_Iic.2 c)) b

theorem Shrinks.mem {φ : L.toSubgroup} {U} (h : Shrinks S φ U) {s : ℕ → GQ} (hs : ∀ᶠ m in NatHyperfilter, s m ∈ U m) :
    ofSeq p s ∈ L.toSubgroup := Place.Aux.mem φ.2 (ramKer_le L S (h.lim s hs))

theorem Shrinks.subset {φ : L.toSubgroup} {U} (h : Shrinks S φ U) (hG : IsFieldSeq L.toSubgroup G) :
    ∀ᶠ m in NatHyperfilter, ∀ s ∈ U m, s ∈ G m := los_eventually_forall fun s hs => (hG s).1 (h.mem hs)

theorem Deep.exists_gens (hG : IsFieldSeq L.toSubgroup G) : ∃ (ι : Type) (_ : Finite ι), ∀ᶠ m in NatHyperfilter, ∃ K : LimitField p,
    IsFixedField K.toSubgroup ∧ K.toSubgroup.comap (ofAbsGaloisRat p) = G m ∧ ∃ x : ι → K.toSubgroup, Gens x := by
  have hT := (isLevel_pPlaces L.toSubgroup).toIsPrimeSet
  obtain ⟨Y⟩ := FixedSeq.nonempty hT
  let X : FixedSeq L (pPlaces p) := ⟨hT.stable, Y.K', fun _ => pPlaces p, Y.fixed, fun _ => (isLevel_pPlaces _).stable,
    ⟨1, fun _ => ⟨{p}, le_rfl, fun w h => ⟨p, by simp, h.symm⟩⟩⟩, Y.field, fun v => by
      simp only [ofQ_mem_pPlaces]; exact (Eq.congr_left (char_ofSeq _)).trans Germ.coe_eq⟩
  have : IsFiniteZpModule p (Cl L.toSubgroup (pPlaces p)) := ⟨hp.out, inferInstance, inferInstance, inferInstance,
    fun U g => (Cl.exists_pow_mem U).imp fun _ h => h g, (Cl.fg hT).imp fun _ h g => h.ge (Subgroup.mem_top g)⟩
  let U : OpenSubgroup (Cl L.toSubgroup (pPlaces p)) := ⟨_, IsFiniteZpModule.isOpen_range_pow (p := p) _ 1⟩
  have hs (a : _ ⧸ U.toSubgroup) : ∃ s, ofSeq p s ∈ L.toSubgroup ∧ QuotientGroup.mk (cl L (pPlaces p) (ofSeq p s)) = a := by
    obtain ⟨g, rfl⟩ := (QuotientGroup.mk_surjective.comp (toCl_surjective _ _)) a
    obtain ⟨s, hs⟩ := (FixedSeq.classField U).exists_ofSeq g
    have k := FixedSeq.mem_classField.1 hs
    refine ⟨s, Place.Aux.mem g.2 k.1, ?_⟩
    rw [← mul_inv_cancel_left g.1 (ofSeq p s), cl_mul g.2 k.1, QuotientGroup.mk_mul_of_mem _ k.2, cl_coe]; rfl
  choose s mem hs using hs
  let P m (f : X.Cl' m →ₜ* Multiplicative (ZMod p)) := (∀ a, f (cl _ _ (ofAbsGaloisRat p (s a m))) = 1) → f = 1
  have hf (m) : ∃ f, P m f → ∀ f, P m f := by
    by_cases h : ∀ f, P m f
    exacts [⟨1, fun _ => h⟩, (not_forall.1 h).imp fun _ h k => (h k).elim]
  choose f hf using hf
  have tors (b : Multiplicative (ZMod p)) : b ^ p ^ 1 = 1 := Multiplicative.ext (by simp)
  have key : ∀ᶠ m in NatHyperfilter, P m (f m) := los_eventually_imp fun h => by
    obtain ⟨F, hF⟩ := X.exists_lim ⟨1, tors⟩ f
    have one (c) : F c = 1 := by
      obtain ⟨m, a, b⟩ := (h.and (hF _ (mem c))).exists
      obtain ⟨y, hy⟩ := QuotientGroup.eq.1 (hs c)
      have := congr_arg F hy
      rwa [powMonoidHom_apply, map_pow, tors, map_mul, map_inv, ← b, show (fun m => ⇑(f m)) m _ = _ from a _, inv_one, one_mul, eq_comm] at this
    exact (hF.unique (g := 1) fun _ _ => .of_forall fun _ => (one _).symm).mono fun m h => ContinuousMonoidHom.ext h
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  refine ⟨_ ⧸ U.toSubgroup, this, ?_⟩
  filter_upwards [key, hG.unique (G₁ := fun m => (Y.K' m).toSubgroup.comap (ofAbsGaloisRat p)) Y.field,
    eventually_all.2 fun a => (Y.field _).1 (mem a)] with m a b c
  exact ⟨_, Y.fixed m, b, fun a => ⟨_, c a⟩, fun g hg => hf m a g fun a => (congr_arg g (cl_of_mem (c a))).trans (hg a)⟩

theorem Deep.HasMu.eventually (h : HasMu L.toSubgroup) (hG : IsFieldSeq L.toSubgroup G) :
    ∀ᶠ m in NatHyperfilter, ∀ g : 𝔾 p, toAbsoluteGalois p g ∈ G m → ArtinSoluble.Aux.epsMod p 1 g = 1 := by
  obtain ⟨E, hE, e⟩ := exists_isLocallyConstant_epsMod_eq (p := p) 1
  refine los_eventually_forall fun g hg => (eventually_apply_ultralimit hE fun m => toAbsoluteGalois p (g m)).mono fun m k => ?_
  rw [e, k, ← toAbsGaloisRat_ofSeq (p := p), ← e]; exact h _ ((hG _).2 hg)

theorem isLimFn_twist {χ : LimitFieldTwist L} (h : UnrOut S χ) : IsLimFn S (fn χ) :=
  ⟨⟨fun g a b => by simp [mul_comm], fun w hw g i hi => by simp [h w hw i hi]⟩, (fn χ).continuous⟩

theorem exists_tends {f : L.toSubgroup → ℂ_[p]} (hf : IsLimFn S f) (hG : IsFieldSeq L.toSubgroup G) (hS : IsSetSeq S S') :
    ∃ f', Tends f' f ∧ (∀ᶠ m in NatHyperfilter, IsFn (G m) (S' m) (f' m)) ∧ ∀ m a, ∃ g, f' m a = f g := by
  obtain ⟨f', h, k⟩ := IsLimFn.exists_seq' ⟨hf.toIsAb.comp (algebraMap ℂ_[p] (Ultra ℂ_[p])), (continuous_algebraMap _ _).comp hf.cont⟩
    hG hS (fun g _ => f g) fun g => .const _
  exact ⟨f', by rintro s ⟨_, hg⟩ rfl; exact Ultra.hasLim_const_iff.1 (h s hg), k⟩

end ArtinSoluble.L.Multivectors
