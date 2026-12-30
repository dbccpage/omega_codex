import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Limit.Test
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.TowerDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Measures.FrobeniusSequences
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
noncomputable section
namespace ArtinAllFields.EF.MC.DeterminantLimit
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter
open Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K : Fld E} {S T : K.Lev} {S' T' : ℕ → K.Lev} (hK : IsFixedField K.G) (st : Stages S S')

theorem toGQ_std_eq_toGQ (g : K.G) : toAbsoluteGalois p (std hK g) = toAbsoluteGalois p g := toAbsGaloisRat_ofAbsGaloisRat _

include st in
theorem stage_fixed (m) : ∀ w ∈ S' m, w.IsFixed := fun w h =>
  let ⟨_, k⟩ := st.bdd; let ⟨_, _, k⟩ := k m; (k w h).imp fun _ e => e.2.symm

theorem char_ofSeq {v : ℕ → QPlace} {l : ℕ} : (Place.ofSeq p v).char = Germ.const l ↔ ∀ᶠ m in NatHyperfilter, (v m).char = l := by
  rw [Place.char_ofSeq]; exact Germ.coe_eq

theorem char_ofQ (v : QPlace) : (Place.ofQ p v).char = Germ.const v.char := Place.char_ofSeq _

include hK

theorem exists_stages (S : K.Lev) : ∃ S', Stages S S' := by
  obtain ⟨X⟩ := FixedSeq.nonempty (K := K.K) S.isLevel.toIsPrimeSet
  have e : ∀ᶠ m in NatHyperfilter, ∀ s, ofAbsGaloisRat p s ∈ (X.K' m).toSubgroup ↔ ofAbsGaloisRat p s ∈ K.G :=
    los fun s => ((ae_iff.1 (X.field s)).and (ae_iff.1 (ofSeq_mem hK (s := s)))).mono fun _ h => h.1.trans h.2.symm
  have : Nonempty QPlace := (QPlace.exists_char_eq (Fact.out : p.Prime)).nonempty
  have pp : ∀ᶠ m in NatHyperfilter, ∀ v : QPlace, v.char = p → Place.ofQ p v ∈ X.S' m :=
    los fun v => Ultrafilter.eventually_imp.2 fun h => (X.set v).1 (S.isLevel.pPlaces_subset (char_ofSeq.2 h))
  have lev : ∀ᶠ m in NatHyperfilter, IsLevel K.G (X.S' m) := by
    filter_upwards [e, pp] with m e pp
    replace e : (X.K' m).toSubgroup = K.G := by ext g; rw [← FixedSeq.ofAbsGaloisRat_mem hK, ← e, FixedSeq.ofAbsGaloisRat_mem (X.fixed m)]
    refine ⟨e ▸ X.isPrimeSet m, fun w h => ?_⟩
    obtain ⟨v, c, ⟨g, o, rfl⟩, -⟩ := Place.IsFixed.exists_qPlace ⟨p, h⟩
    exact X.stable m g (X.fixed m g o) _ (pp v (Germ.const_inj.1 (c.symm.trans h)))
  have k (m) : ∃ n, IsLevel K.G (X.S' n) ∧ (IsLevel K.G (X.S' m) → n = m) := by
    by_cases h : IsLevel K.G (X.S' m)
    exacts [⟨m, h, fun _ => rfl⟩, lev.exists.imp fun _ k => ⟨k, (absurd · h)⟩]
  choose n l k using k
  exact ⟨fun m => ⟨_, l m⟩, X.bdd.imp fun _ h m => h _, fun v => (X.set v).trans (eventually_congr (lev.mono fun m h =>
    show _ ↔ _ ∈ X.S' (n m) by rw [k m h]))⟩

theorem stages_const (h : ∀ w ∈ S, w.IsFixed) : Stages S fun _ => S := by
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, ∀ w ∈ S, ∃ ℓ ∈ T, Germ.const ℓ = w.char :=
    ⟨(S.isLevel.finite.preimage (f := Germ.const) fun _ _ _ _ => Germ.const_inj.1).toFinset, fun w m =>
      (h w m).imp fun _ e => ⟨(Set.Finite.mem_toFinset _).2 ⟨w, m, e⟩, e.symm⟩⟩
  refine ⟨⟨_, fun _ => ⟨T, le_rfl, hT⟩⟩, fun v => ?_⟩
  suffices k : ∀ l, (∀ᶠ m in NatHyperfilter, (v m).char = l) → (Place.ofSeq p v ∈ S ↔ ∀ᶠ m in NatHyperfilter, Place.ofQ p (v m) ∈ S) by
    refine ⟨fun m => (h _ m).elim fun l e => (k l (char_ofSeq.1 e)).1 m, fun m => ?_⟩
    obtain ⟨l, -, e⟩ := (Ultrafilter.eventually_exists_mem_iff T.finite_toSet).1 (m.mono fun _ => hT _)
    exact (k l (e.mono fun _ e => Germ.const_inj.1 (e.trans (char_ofQ _)).symm)).2 m
  intro l e
  obtain ⟨n, rfl⟩ := e.exists
  obtain ⟨s, hs⟩ : ∃ s : ℕ → GQ, ∀ᶠ m in NatHyperfilter, s m • v n = v m := (e.mono fun _ e => QPlace.exists_smul_eq e.symm).choice
  have near : ∀ᶠ m in NatHyperfilter, ofAbsGaloisRat p (s m * (ulim s)⁻¹) ∈ K.G :=
    (tendsto_ultralimit s).mul_const (ulim s)⁻¹ ((FixedSeq.isOpen_comap hK).mem_nhds (by rw [mul_inv_cancel]; exact one_mem _))
  rw [← Place.ofSeq_congr hs, ← Place.ofSeq_smul, ae_iff]
  filter_upwards [hs, near] with m a b
  rw [← a, ← S.smul_mem_iff (w := ofSeq p s • _) (g := ofAbsGaloisRat p (s m) * (ofSeq p s)⁻¹) ((FixedSeq.ofAbsGaloisRat_mem hK).1 (by simpa [toAbsGaloisRat_ofSeq] using b)),
    mul_smul, inv_smul_smul]
  exact iff_of_eq congr($(Place.ofSeq_smul (p := p) (fun _ => s m) fun _ => v n) ∈ S).symm

include st in
theorem stages_mod (k : Stages T T') (l : S ≤ T) : ∀ᶠ m in NatHyperfilter, MC.Mod (S' m) (T' m) := by
  have : Nonempty QPlace := (QPlace.exists_char_eq (Fact.out : p.Prime)).nonempty
  have e : ∀ᶠ m in NatHyperfilter, ∀ v : QPlace, Place.ofQ p v ∈ S' m → Place.ofQ p v ∈ T' m :=
    los fun v => Ultrafilter.eventually_imp.2 fun h => (k.set v).1 (l ((st.set v).2 h))
  refine e.mono fun m e => ⟨fun w h => ?_, stage_fixed k m⟩
  obtain ⟨v, c, ⟨g, o, rfl⟩, -⟩ := (stage_fixed st m w h).exists_qPlace
  exact ((T' m).smul_mem_iff (hK g o)).2 (e v (((S' m).smul_mem_iff (hK g o)).1 h))

theorem exists_conj {w : Place p} (h : w.IsFixed) : ∃ n, std hK n = 1 ∧ ∀ g : K.G, ↑g ∈ w.D → std hK g = n * g * n⁻¹ := by
  obtain ⟨v, -, ⟨n, o, rfl⟩, b, -⟩ := h.exists_qPlace
  refine ⟨⟨n, hK n o⟩⁻¹, Subtype.ext (by simp [coe_std, o]), fun g m => Subtype.ext ?_⟩
  exact (Place.bijOn_ofQ (p := p) v).1.injOn (Place.ofAbsGaloisRat_mem_D_ofQ.2 (b.mapsTo m)) (by simpa using Place.mem_D_smul.1 m) (by simp [toGQ_std_eq_toGQ, o])

variable {R ι : Type} [CommRing R] [IsCNL R] [Fintype ι] [DecidableEq ι] {X : K.Lev} {x : MatRep K.G ι R} {x' : ℕ → MatRep K.G ι R}

theorem rep_std (h : x.IsRep R S.set) (fix : ∀ w ∈ S, w.IsFixed) (g) : x (std hK g) = x g := by
  ext i k
  refine sub_eq_zero.1 ((Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top).le (Ideal.mem_iInf.2 fun e => Ideal.Quotient.eq.1 ?_))
  let y := x.map (Ideal.Quotient.mk (maximalIdeal R ^ e))
  have o : IsOpen (MonoidHom.ker y : Set K.G) := Subgroup.isOpen_of_mem_nhds _ ((MatRep.cont_iff.1 h.cont e).mono fun g h =>
    (Matrix.ext fun i k => Ideal.Quotient.eq.2 (h i k)).trans (Ideal.Quotient.mk (maximalIdeal R ^ e)).mapMatrix.map_one)
  obtain ⟨n, m : y n = 1, e⟩ := isFixedField_of_unramOutside (K := K.K) hK S.isLevel.toIsPrimeSet fix
    (L := ⟨(MonoidHom.ker y).map K.G.subtype, K.K.isOpen.isOpenMap_subtype_val _ o⟩)
    (fun w n g m => ⟨⟨g, m.2⟩, by simp [y, h.unr ⟨g, m.2⟩ ⟨w, n, m.1⟩], rfl⟩) (g⁻¹ * std hK g).1 (by simp [toGQ_std_eq_toGQ])
  have : y (std hK g) = y g := by rw [← mul_one (y g), ← m, ← map_mul, show n = _ from Subtype.ext e, mul_inv_cancel_left]
  exact congr($this i k)

include st

theorem rep_const {e : ℕ} (nil : maximalIdeal R ^ e = ⊥) (h : MC.Small S x) (h' : ∀ᶠ m in NatHyperfilter, MC.Small (S' m) (x' m)) (lim : RepLim x' x)
    {w : Place p} (f : w.IsFixed) : ∀ᶠ m in NatHyperfilter, ∀ g : K.G, ↑g ∈ w.D → x' m g = x (std hK g) := by
  obtain ⟨v, -, -, b, -⟩ := f.exists_qPlace
  refine los fun g => Ultrafilter.eventually_imp.2 fun d => ?_
  have mem : ofSeq p (fun m => toAbsoluteGalois p (g m)) ∈ K.G := (ofSeq_mem hK).2 (.of_forall fun m => (std hK (g m)).2)
  have t : Tendsto (fun m => std hK (g m)) NatHyperfilter (nhds ⟨_, mem⟩) := tendsto_subtype_rng.2 (Multivectors.tendsto_ofAbsGaloisRat (d.mono fun _ m => b.mapsTo m))
  simp only [← Matrix.ext_iff, eventually_all]
  intro i k
  filter_upwards [h', lim (fun m => toAbsoluteGalois p (g m)) i k e, t.eventually (isCont_self_iff.1 (h.isRep.cont i k) e _)] with m s a c
  simp only [nil, Ideal.mem_bot, sub_eq_zero] at a c
  rw [c, ← rep_std hK s.isRep (stage_fixed st m), ← x.extZero_of_mem, ← a, ← coe_std hK, MatRep.extZero_of_mem _ (std hK _).2]

theorem lim_glob (hX : ∀ w ∈ X, w.IsFixed) (l : X ≤ S) (c : 𝔸 R X.H) :
    IsLim (fun m => glob X (S' m) c) (measureRingMap (algebraMap R (UltraRing R)) (glob X S c)) := (isLim_iff hK st).2 fun τ q => by
  let φ (S : K.Lev) := S.art.comp (X.mapH S le_rfl)
  let N : Subgroup X.H := ⟨⟨⟨{a | ∀ᶠ m in NatHyperfilter, τ.F (φ S a) = τ.f m (φ (S' m) a)},
    fun a b => (Eventually.and a b).mono fun _ h => by simp only [map_mul, h.1, h.2]⟩, by simp⟩, by simp⟩
  have top : QuotientGroup.mk' N = 1 := X.hom_ext fun w hw a ha => (QuotientGroup.eq_one_iff _).2 <| by
    lift a to K.G using ha.2
    have k {S} (l : X ≤ S) : φ S (X.loc w a) = toCl _ _ a := (congrArg S.art (X.levelNormHom_loc S le_rfl hw a.2)).trans (S.artin_loc (l hw) a ha.1)
    obtain ⟨n, -, hn⟩ := exists_conj hK (hX w hw)
    refine ((stages_mod hK (stages_const hK hX) st l).and (τ.lim' hK fun _ => toAbsoluteGalois p a)).mono fun m h => ?_
    rw [k l, k h.1.le, ← (fseq hK st).proPClassGroup_ofAbsGaloisRat (m := m) a]
    refine .trans (show _ = τ.F (cl _ _ (std hK a).1) from ?_) h.2.symm
    rw [cl_coe, hn a ha.1]; simp
  obtain ⟨s, d⟩ := IsFiniteZpModule.fg (G := X.H)
  have ae : ∀ᶠ m in NatHyperfilter, ∀ a ∈ s, τ.F (φ S a) = τ.f m (φ (S' m) a) := s.eventually_all.2 fun a _ => (QuotientGroup.eq_one_iff (N := N) a).1 congr($top a)
  change IsLaurentUltralimit (fun m => cf _ (push _ (φ _) c) q) (cf _ (mapCoeff _ _ (push _ (φ S) c)) q)
  simp only [fibreMeasure_mapCoeff, cf_push_eq_cf_comp]
  refine (IsLaurentUltralimit.const _).congr (ae.mono fun m e => congrArg (cf · c q) (DFunLike.ext' ((map_continuous _).ext_on d (map_continuous _) ?_)))
  exact MonoidHom.eqOn_closure (f := (τ.F.comp (φ S)).toMonoidHom) (g := ((τ.f m).comp (φ _)).toMonoidHom) e

theorem Test.tame (τ : Test S S') {X'} (xx : Stages X X') (tt : Stages T T') (h : Tame X.set T.set τ.F) :
    ∀ᶠ m in NatHyperfilter, Tame (X' m).set (T' m).set (τ.f m) := by
  have : Nonempty QPlace := (QPlace.exists_char_eq (Fact.out : p.Prime)).nonempty
  have k {T : K.Lev} {T'} (tt : Stages T T') (D : Place p → Subgroup (𝔾 p)) (d : QPlace → Subgroup GQ)
      (e : ∀ v, D (.ofSeq p v) = limSub p fun m => d (v m)) (h : ∀ w ∈ T, ∀ g : K.G, ↑g ∈ D w → τ.F (S.toCl g) = 1) :
      ∀ᶠ m in NatHyperfilter, ∀ v (g : K.G), Place.ofQ p v ∈ T' m → toAbsoluteGalois p g ∈ d v → τ.f m (toCl _ _ g) = 1 := by
    refine los fun v => los fun g => Ultrafilter.eventually_imp.2 fun a => Ultrafilter.eventually_imp.2 fun b => ?_
    have mem : ofSeq p (fun m => toAbsoluteGalois p (g m)) ∈ K.G := (ofSeq_mem hK).2 (.of_forall fun m => (std hK (g m)).2)
    refine (τ.lim _ mem).mono fun m l => (congrArg (τ.f m) ((fseq hK st).proPClassGroup_ofAbsGaloisRat (m := m) (g m))).symm.trans (l.trans ?_)
    rw [cl_of_mem mem]
    exact h _ ((tt.set v).2 a) _ (e v ▸ ofSeq_mem_limSub b)
  filter_upwards [k xx _ _ Place.D_ofSeq h.1, k tt _ _ Place.I_ofSeq h.2] with m a b
  constructor <;> intro w hw g hg
  · obtain ⟨v, -, ⟨n, o, rfl⟩, d, -⟩ := (stage_fixed xx m w hw).exists_qPlace
    exact a v g (((X' m).smul_mem_iff (hK n o)).1 hw) (d.mapsTo hg)
  · obtain ⟨v, -, ⟨n, o, rfl⟩, -, d, -⟩ := (stage_fixed tt m w hw).exists_qPlace
    exact b v g (((T' m).smul_mem_iff (hK n o)).1 hw) (d.mapsTo hg)

theorem isKer_stage (hX : ∀ w ∈ X, w.IsFixed) (tt : Stages T T') {U} (h : IsKer X.set T.set U) :
    ∀ᶠ m in NatHyperfilter, IsKer X.set (T' m).set (openKernel ((test hK st U).f m)) :=
  have : IsCyclic (test hK st U).Q := h.cyclic
  ((test hK st U).tame hK st (stages_const hK hX) tt h.tame).mono fun m k =>
    ⟨isCyclic_of_injective _ (QuotientGroup.kerLift_injective ((test hK st U).f m).toMonoidHom),
      fun w a g b => (QuotientGroup.eq_one_iff _).2 (k.1 w a g b), fun w a g b => (QuotientGroup.eq_one_iff _).2 (k.2 w a g b)⟩

end ArtinAllFields.EF.MC.DeterminantLimit
