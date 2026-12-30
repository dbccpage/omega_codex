import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Sign.Relation
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Limit.Test
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
noncomputable section
namespace ArtinAllFields.EF.MC.CharacterRelations
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Filter DeterminantLimit
open MonoidAlgebra (single mapRingHom)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K F : Fld E} {S T : K.Lev} {T' : ℕ → K.Lev} {R R' Δ ι : Type} [CommRing R] [IsCNL R] [CommRing R'] [IsCNL R']
  [CommGroup Δ] [Fintype Δ] [TopologicalSpace Δ] [DiscreteTopology Δ] [Fintype ι] [DecidableEq ι]

theorem mem_of_sup {J : Ideal R} {x} (h : ∀ n : ℕ, x ∈ maximalIdeal R ^ n ⊔ J) : x ∈ J := by
  refine (Submodule.Quotient.mk_eq_zero J).1 (IsHausdorff.haus' (I := maximalIdeal R) _ fun n => SModEq.zero.2 ?_)
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h n)
  rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero J).2 hb, add_zero, ← mul_one a, ← smul_eq_mul, Submodule.Quotient.mk_smul]
  exact Submodule.smul_mem_smul ha trivial

theorem ultra_ker (f : R →+* R') [IsLocalHom f] {x} (h : UltraRing.map f x = 0) : x ∈ (RingHom.ker f).map (algebraMap R _) := by
  obtain ⟨x, rfl⟩ := UltraRing.mk_surjective x
  refine mem_of_sup fun n => ?_
  rw [UltraRing.maximalIdeal_eq, ← Ideal.map_pow, ← Ideal.map_sup, UltraRing.mk_mem_map le_sup_left]
  have := f.kerLift.domain_nontrivial
  have : IsCNL (R ⧸ RingHom.ker f) := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  obtain ⟨e, le⟩ := chevalley (fun e : ℕ => (maximalIdeal R' ^ e).comap f.kerLift) (Antitone.directed_ge fun _ _ l => Ideal.comap_mono (Ideal.pow_le_pow_right l))
    (by rw [← Ideal.comap_iInf, Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R').ne_top, Ideal.comap_bot_of_injective _ f.kerLift_injective]) n
  rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk (RingHom.ker f)) Ideal.Quotient.mk_surjective, ← Ideal.map_pow] at le
  exact (UltraRing.mk_eq_zero.1 ((UltraRing.map_mk f x).symm.trans h) e).mono fun m k => Ideal.mem_quotient_iff_mem_sup.1 (le k)

open TensorProduct in
theorem flat_iInf {A B J : Type} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B] [Finite J] {𝔞 : J → Ideal A} {x : B}
    (h : ∀ k, x ∈ (𝔞 k).map (algebraMap A B)) : x ∈ (⨅ k, 𝔞 k).map (algebraMap A B) := by
  classical
  let _ := Fintype.ofFinite J
  have iff (I : Ideal A) : x ∈ I.map (algebraMap A B) ↔ x ⊗ₜ[A] I.mkQ 1 = 0 := by
    rw [← Submodule.restrictScalars_mem A, ← Ideal.smul_top_eq_map, ← Submodule.Quotient.mk_eq_zero, ← (tensorQuotEquivQuotSMul B I).symm.map_eq_zero_iff]; rfl
  have e : LinearMap.ker (LinearMap.pi fun k => (𝔞 k).mkQ) = ⨅ k, 𝔞 k := by simp [LinearMap.ker_pi]
  refine (iff _).2 (Module.Flat.lTensor_preserves_injective_linearMap _ (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ e.ge e.le)) ?_)
  rw [map_zero]
  exact (piRight A A B fun k => A ⧸ 𝔞 k).map_eq_zero_iff.1 (funext fun k => (iff _).1 (h k))

variable (K) in
def lev (N : ℕ) : K.Lev := ⟨{w | ∃ ℓ ≤ N + p, Germ.const ℓ = w.char}, ⟨fun g _ w h => by simpa only [Set.mem_setOf_eq, Place.char_smul] using h,
  ((Set.finite_Iic (N + p)).image Germ.const).subset (Set.image_subset_iff.2 fun _ h => h)⟩, fun _ h => ⟨p, le_add_self, Eq.symm h⟩⟩

theorem lev_fixed (N) : ∀ w ∈ lev K N, w.IsFixed := fun _ ⟨ℓ, _, e⟩ => ⟨ℓ, e.symm⟩

variable (K) in
theorem lev_mem {H} {s : Set (Place p)} (h : IsLevel H s) : ∀ᶠ N in atTop, ∀ w ∈ s, w.IsFixed → w ∈ lev K N := by
  obtain ⟨n, hn⟩ := (h.1.2.preimage (f := Germ.const) fun _ _ _ _ => Germ.const_inj.1).bddAbove
  exact (eventually_ge_atTop n).mono fun N l w m ⟨ℓ, e⟩ => ⟨ℓ, le_add_right ((hn ⟨w, m, e⟩).trans l), e.symm⟩

variable (K) in
theorem lev_ge {S : F.Lev} (h : ∀ w ∈ S, w.IsFixed) : ∀ᶠ N in atTop, S.set ⊆ (lev K N).set := (lev_mem K S.isLevel).mono fun _ k w m => k w m (h w m)

variable (K) in
theorem lev_unr (h : IsFixedField F.G) : ∀ᶠ N in atTop, UnramOutside K.G F.G (lev K N).set := by
  obtain ⟨s, l, k⟩ := LimitField.exists_level F.K
  refine (lev_mem K l).mono fun N m w hw => inf_le_left.trans ?_
  by_cases f : w.IsFixed
  · exact k w fun i => hw (m w i f)
  · exact fun g hg => h g (Place.IsMoving.toAbsoluteGalois_eq_one_of_mem_inertia f hg)

theorem cf_coeff_sp_eq_cf_prod {A G H Q : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H] [CommGroup Q] [TopologicalSpace Q]
    [DiscreteTopology Q] (ν : H →ₜ* G) (π : H →ₜ* Δ) (f : G →ₜ* Q) (θ : Iwasawa A H) (δ q) : cf f ((sp ν π θ).coeff δ) q = cf (π.prod (f.comp ν)) θ (δ, q) := by
  have ev {G Q : Type} [CommGroup G] [TopologicalSpace G] [CommGroup Q] [TopologicalSpace Q] [DiscreteTopology Q] (f : G →ₜ* Q) : IsEv (FixedSeq.toFin A f).toRingHom :=
    let ⟨U, a, _, _, e⟩ := FixedSeq.toFin_eq (A := A) f; ⟨U, (MonoidAlgebra.mapDomainAlgHom A A a).toRingHom, e⟩
  have := (((ev f).comp MonoidAlgebra.singleOneRingHom).sp ν π (mapRingHom Δ (FixedSeq.toFin A f).toRingHom) (by simp)).ext
    ((ev (π.prod (f.comp ν))).comp MonoidAlgebra.curryRingEquiv.toRingHom) (by simp [Prod.one_eq_mk, -Prod.mk_one_one]) (by simp [FixedSeq.toFin]) θ
  refine Eq.trans (by simp [cf]) (congr((($this).coeff δ).coeff q).trans ?_)
  first | rfl | simp [cf, MonoidAlgebra.curryRingEquiv]

variable (hK : IsFixedField K.G)
include hK

theorem isLim_coeff_splitHom (ex : IsInGaloisPExtension K F) (st : Stages T T') {a' : ∀ m, 𝔸 R ((T' m).above ex.le).LevelClassGroup} {a : 𝔸 _ (T.above ex.le).LevelClassGroup} (h : IsLim a' a)
    {ν : (T.above ex.le).LevelClassGroup →ₜ* T.LevelClassGroup} {ν' : ∀ m, ((T' m).above ex.le).LevelClassGroup →ₜ* (T' m).LevelClassGroup} (e : ∀ g ∈ F.G, ν (cl _ _ g) = cl _ _ g)
    (e' : ∀ m, ∀ g ∈ F.G, ν' m (cl _ _ g) = cl _ _ g) {π : (T.above ex.le).LevelClassGroup →ₜ* Δ} {π' : ∀ m, ((T' m).above ex.le).LevelClassGroup →ₜ* Δ}
    (l : ∀ s, ofSeq p s ∈ F.G → ∀ᶠ m in NatHyperfilter, π' m (cl _ _ (ofAbsGaloisRat p (s m))) = π (cl _ _ (ofSeq p s))) (δ) :
    IsLim (fun m => (sp (ν' m) (π' m) (a' m)).coeff δ) ((sp ν π a).coeff δ) := (isLim_iff hK st).2 fun τ q => by
  simp only [cf_coeff_sp_eq_cf_prod]
  refine (isLim_iff ex.fixed ⟨st.1, st.2⟩).1 h ⟨Δ × τ.Q, π.prod (τ.F.comp ν), fun m => (π' m).prod ((τ.f m).comp (ν' m)), fun s hs => ?_⟩ (δ, q)
  filter_upwards [l s hs, τ.lim s (ex.le hs), (ofSeq_mem ex.fixed).1 hs] with m h₁ h₂ h₃
  exact Prod.ext h₁ ((congrArg (τ.f m) (e' m _ h₃)).trans (h₂.trans (congrArg τ.F (e _ hs).symm)))

theorem lim_mult (st : Stages T T') {I : Type} [Fintype I] {Δ : I → Type} [∀ i, CommGroup (Δ i)] [∀ i, Fintype (Δ i)] {c : Cyc Δ} {n}
    {a' b' : ∀ m i, MonoidAlgebra (𝔸 R (T' m).LevelClassGroup) (Δ i)} (h : ∀ m, c.Mult n (a' m) (b' m)) {a b : ∀ i, MonoidAlgebra (𝔸 (UltraRing R) T.LevelClassGroup) (Δ i)}
    (ha : ∀ i δ, IsLim (fun m => (a' m i).coeff δ) ((a i).coeff δ)) (hb : ∀ i δ, IsLim (fun m => (b' m i).coeff δ) ((b i).coeff δ)) : c.Mult n a b := by
  obtain ⟨C, _, f, g, l, su⟩ : ∃ (C : Type) (_ : CommRing C) (f : ∀ m, C →+* 𝔸 R (T' m).LevelClassGroup) (g : C →+* 𝔸 (UltraRing R) T.LevelClassGroup), (∀ x, IsLim (f · x) (g x)) ∧
      ∀ {u : ∀ m, 𝔸 R (T' m).LevelClassGroup} {v}, IsLim u v → ∃ x, (∀ m, f m x = u m) ∧ g x = v := by
    refine ⟨MvPolynomial {x : (∀ m, 𝔸 R (T' m).LevelClassGroup) × 𝔸 (UltraRing R) T.LevelClassGroup // IsLim x.1 x.2} ℤ, inferInstance, fun m => MvPolynomial.eval₂Hom (Int.castRingHom _) (·.1.1 m),
      MvPolynomial.eval₂Hom (Int.castRingHom _) (·.1.2), fun x => ?_, fun {u v} h => ⟨.X ⟨(u, v), h⟩, by simp⟩⟩
    induction x using MvPolynomial.induction_on with
    | C n => simpa only [MvPolynomial.eval₂Hom_C, Int.coe_castRingHom] using lim_int hK st n
    | add _ _ h k => simpa only [RingHom.map_add] using lim_add hK st h k
    | mul_X _ x h => simpa only [RingHom.map_mul, MvPolynomial.eval₂Hom_X'] using lim_mul hK st h x.2
  have ex {a' : ∀ m i, MonoidAlgebra (𝔸 R (T' m).LevelClassGroup) (Δ i)} {a : ∀ i, MonoidAlgebra (𝔸 (UltraRing R) T.LevelClassGroup) (Δ i)}
      (h : ∀ i δ, IsLim (fun m => (a' m i).coeff δ) ((a i).coeff δ)) :
      ∃ x : ∀ i, MonoidAlgebra C (Δ i), a' = (fun m i => mapRingHom _ (f m) (x i)) ∧ a = fun i => mapRingHom _ g (x i) := by
    choose x hx using fun i δ => su (h i δ)
    refine ⟨fun i => .ofCoeff (Finsupp.equivFunOnFinite.symm (x i)), ?_, ?_⟩ <;> ext <;> simp [hx]
  obtain ⟨a, rfl, rfl⟩ := ex ha
  obtain ⟨b, rfl, rfl⟩ := ex hb
  exact Cyc.mult_of_sep (l := NatHyperfilter) f g (fun x y => lim_unique hK st (l x) (l y)) (.of_forall h)

variable (hS : ∀ w ∈ S, w.IsFixed)
include hS

theorem hom_const {M : Type} [Monoid M] (f : K.G →* M) (op : ∀ᶠ g in nhds 1, f g = 1) (un : ∀ g ∈ inertiaOff K.G S.set, f g = 1) {s} (h : ofSeq p s ∈ K.G) :
    ∀ᶠ m in NatHyperfilter, ∃ k, f ⟨ofAbsGaloisRat p (s m), k⟩ = f ⟨_, h⟩ := by
  have fx := isFixedField_of_unramOutside hK S.isLevel.1 hS (L := ⟨f.ker.map K.G.subtype, K.K.isOpen.isOpenMap_subtype_val _ (f.ker.isOpen_of_mem_nhds op)⟩)
    fun w hw g hg => ⟨⟨g, hg.2⟩, un _ ⟨w, hw, hg.1⟩, rfl⟩
  have e : toAbsoluteGalois p (ofSeq p ((fun _ => (toAbsoluteGalois p (ofSeq p s))⁻¹) * s)) = 1 := by
    rw [map_mul, map_mul]; exact (congrArg (· * _) (toAbsGaloisRat_ofAbsGaloisRat (p := p) _)).trans (inv_mul_cancel _)
  filter_upwards [(Z.toGQ_ofSeq_mem_iff_eventually (p := p) ⟨_, FixedSeq.isOpen_comap fx⟩ _).1 (by rw [e]; exact one_mem _), (ofSeq_mem hK).1 h] with m a b
  obtain ⟨v, hv, e⟩ := (FixedSeq.ofAbsGaloisRat_mem fx (g := (ofSeq p s)⁻¹ * ofAbsGaloisRat p (s m))).1 (by rw [map_mul (toAbsoluteGalois p), map_inv, toAbsGaloisRat_ofAbsGaloisRat]; exact a)
  exact ⟨b, by rw [← show (⟨_, h⟩ * v : K.G) = ⟨_, b⟩ from Subtype.ext (mul_eq_of_eq_inv_mul e), map_mul, show f v = 1 from hv, mul_one]⟩

theorem cl_const (π : S.LevelClassGroup →ₜ* Δ) (s) (h : ofSeq p s ∈ K.G) : ∀ᶠ m in NatHyperfilter, π (cl _ _ (ofAbsGaloisRat p (s m))) = π (cl _ _ (ofSeq p s)) := by
  refine (hom_const hK hS (π.comp S.toCl).toMonoidHom (((isOpen_discrete {1}).preimage (π.comp S.toCl).continuous).mem_nhds (map_one (π.comp S.toCl)))
    (fun g ⟨w, hw, hg⟩ => (congrArg π ((cl_coe g).symm.trans (cl_eq_one_of_mem_I hw hg))).trans (map_one π)) h).mono fun m ⟨k, e⟩ => ?_
  rwa [cl_of_mem k, cl_of_mem h]

abbrev fixedTest (l : S ≤ T) (l' : ∀ m, S ≤ T' m) (π : S.LevelClassGroup →ₜ* Δ) : Test T T' :=
  ⟨Δ, π.comp (Cl.map le_rfl l), fun m => π.comp (Cl.map le_rfl (l' m)), fun s h => by
    filter_upwards [cl_const hK hS π s h, (ofSeq_mem hK).1 h] with m e k
    exact (congrArg π (Cl.map_cl le_rfl (l' m) k)).trans (e.trans (congrArg π (Cl.map_cl le_rfl l h).symm))⟩

theorem isLim_const (st : Stages S fun _ => S) (a : 𝔸 R S.LevelClassGroup) : IsLim (S' := fun _ => S) (fun _ => a) (measureRingMap (algebraMap R _) a) :=
  (isLim_iff hK st).2 fun τ q => by
    rw [measureRingMap, fibreMeasure_mapCoeff]
    exact (IsLaurentUltralimit.const _).congr ((FixedSeq.HomLim.unique (X := fseq hK st) (f := fun _ => τ.F) (g := fun m => τ.f m) (F := τ.F) (cl_const hK hS τ.F) τ.lim).mono
      fun m e => congrArg (cf · a q) (ContinuousMonoidHom.ext e))

theorem repLim_const {x : MatRep K.G ι R} (h : x.IsRep R S.set) : RepLim (fun _ => x) x := fun s i k e => by
  by_cases hs : ofSeq p s ∈ K.G
  · let f : K.G →* Matrix ι ι (R ⧸ maximalIdeal R ^ e) := x.map (Ideal.Quotient.mk _)
    refine (hom_const hK hS f ?_ (fun g m => Eq.trans (congrArg (Matrix.map · _) ((h.3 g m).trans (map_one x).symm)) f.map_one) hs).mono fun m ⟨b, e⟩ => ?_
    · exact (eventually_all.2 fun i => eventually_all.2 fun k => isCont_self_iff.1 (h.2 i k) e 1).mono fun g m =>
        Eq.trans (Matrix.ext fun i k => Ideal.Quotient.eq.2 (m i k)) f.map_one
    · simp only [MatRep.extZero, dif_pos hs, dif_pos b]
      exact Ideal.Quotient.eq.1 congr($e i k)
  · exact (Ultrafilter.eventually_not.2 ((ofSeq_mem hK).not.1 hs)).mono fun m b => by simp only [MatRep.extZero, dif_neg hs, dif_neg b]; simp

end ArtinAllFields.EF.MC.CharacterRelations
