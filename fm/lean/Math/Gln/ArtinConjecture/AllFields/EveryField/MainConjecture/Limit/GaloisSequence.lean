import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Limit.GaloisFinite
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Limit.Defs
noncomputable section
namespace ArtinAllFields.EF.MC.DeterminantLimit.GaloisLimit
open ArtinSoluble Filter Function Gal
open ArtinSoluble.Z (los los_eventually_forall los_eventually_imp)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K : Fld E} {S : K.Lev} {S' : ℕ → K.Lev} (hK : IsFixedField K.G) (st : Stages S S')
  {M Q : Type} [Monoid M] [Group Q] {r : K.G →* M} {q : K.G →* Q}

def seq : (ℕ → K.G) →* K.G := ((ofSeq p).comp (((toAbsoluteGalois p).toMonoidHom.comp K.G.subtype).compLeft ℕ)).codRestrict _ fun s =>
  (ofSeq_mem hK).2 (.of_forall fun m => (std hK (s m)).2)

def Tends (r' : ℕ → K.G →* M) (r : K.G →* M) : Prop := ∀ s, ∀ᶠ m in NatHyperfilter, r' m (s m) = r (seq hK s)

theorem exists_seq {s} (h : ofSeq p s ∈ K.G) : ∃ t, (seq hK t).1 = ofSeq p s ∧ ∀ᶠ m in NatHyperfilter, (t m).1 = ofAbsGaloisRat p (s m) := by
  obtain ⟨t, e⟩ := (((ofSeq_mem hK).1 h).mono fun m h => (⟨⟨_, h⟩, rfl⟩ : ∃ g : K.G, g.1 = ofAbsGaloisRat p (s m))).choice
  exact ⟨t, ofSeq_congr (e.mono fun m e => (congrArg (toAbsoluteGalois p) e).trans (toAbsGaloisRat_ofAbsGaloisRat _)), e⟩

theorem exists_field (h : IsLocallyConstant r) : ∃ L : LimitField p, L.toSubgroup ≤ K.G ∧ ∀ g : K.G, g.1 ∈ L.toSubgroup ↔ r g = 1 :=
  ⟨⟨r.ker.map K.G.subtype, K.K.isOpen.isOpenMap_subtype_val _ (h.isOpen_fiber 1)⟩, Subgroup.map_subtype_le _,
    fun _ => Subgroup.mem_map_iff_mem (f := K.G.subtype) Subtype.val_injective⟩

theorem exists_hom {L : LimitField p} (le : L.toSubgroup ≤ K.G) (hL : ∀ g : K.G, g.1 ∈ L.toSubgroup ↔ r g = 1) {X e} {c : K.G → Tor (p ^ e)}
    (h : Test X r c) : ∃ F : Cl L.toSubgroup X →ₜ* Tor (p ^ e), ∀ g : K.G, g.1 ∈ L.toSubgroup → F (cl _ _ g.1) = c g :=
  (Cl.exists_lift (K := L.toSubgroup) (S := X) (fun _ ha => ⟨⟨⊥, isOpen_discrete _⟩, ha, e, Tor.pow⟩)
    ⟨.mk' (c ∘ Subgroup.inclusion le) fun a b => h.2 ⟨a, le a.2⟩ ⟨b, le b.2⟩ ((hL _).1 a.2), h.1.1.continuous.comp (continuous_inclusion le)⟩
    fun w n _ m => h.1.2 _ ⟨w, n, m⟩).imp fun F k g m => by rw [cl_of_mem m, k]; rfl

theorem stab_lim {q'} (lc : IsLocallyConstant q) (lim : Tends hK q' q) (v a) : ∀ᶠ m in NatHyperfilter,
    (∃ g : K.G, g.1 ∈ (Place.ofSeq p v).D ∧ q g = a) ↔ ∃ g : K.G, g.1 ∈ (Place.ofQ p (v m)).D ∧ q' m g = a := by
  simp only [iff_iff_implies_and_implies]
  refine .and (los_eventually_imp fun h => ?_) (los_eventually_imp fun h => ?_)
  · obtain ⟨_, g, d, rfl⟩ := h.exists
    obtain ⟨L, le, hL⟩ := exists_field lc
    rw [Place.D_ofSeq] at d
    obtain ⟨s, d, k⟩ := exists_ofSeq_of_mem_limSub d L
    obtain ⟨t, e, ht⟩ := exists_seq hK ((mul_mem_cancel_left (inv_mem g.2)).1 (le k))
    have := (hL (g⁻¹ * seq hK t)).1 (by rwa [← e] at k)
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    filter_upwards [ht, lim t] with m x y using ⟨t m, x ▸ Z.ofSeq_mem_D (.of_forall fun _ => d m), y.trans this.symm⟩
  obtain ⟨s, hs⟩ := h.choice
  obtain ⟨_, x, y⟩ := (hs.and (lim s)).exists
  refine .of_forall fun _ => ⟨seq hK s, Z.ofSeq_mem_D (hs.mono fun m h => ?_), y.symm.trans x.2⟩
  rw [Place.ofQ, Place.D_ofSeq] at h
  refine limSub_subset ((v m).isClosed_D.preimage (map_continuous (toAbsoluteGalois p))) (fun s k => ?_) h.1
  rw [Set.mem_preimage, toAbsGaloisRat_ofSeq]; exact (v m).isClosed_D.mem_of_tendsto (tendsto_ultralimit s) (.of_forall k)

include hK st

theorem fixed_field {m} (h : Nice (S' m).set r) :
    ∃ L : LimitField p, L.toSubgroup ≤ K.G ∧ IsFixedField L.toSubgroup ∧ ∀ g : K.G, g.1 ∈ L.toSubgroup ↔ r g = 1 :=
  (exists_field h.1).imp fun _ k => ⟨k.1, isFixedField_of_unramOutside hK (S' m).isLevel.1 ((fseq hK st).isFixed m)
    fun w n g x => (k.2 ⟨g, x.2⟩).2 (h.2 _ ⟨w, n, x.1⟩), k.2⟩

theorem map_std {m} (h : Nice (S' m).set r) (g) : r (std hK g) = r g := by
  obtain ⟨L, -, f, k⟩ := fixed_field hK st h
  exact r.eq_iff.2 ((k _).1 (f _ (by simp [coe_std])))

theorem descend (h : Nice S.set q) : ∃ q', Tends hK q' q ∧ ∀ᶠ m in NatHyperfilter, Nice (S' m).set (q' m) := by
  obtain ⟨f, lc, hf⟩ := Z.exists_locallyConstant_seq h.1
  replace hf (s : ℕ → K.G) : ∀ᶠ m in NatHyperfilter, f m (toAbsoluteGalois p (s m)) = q (seq hK s) := hf _ (seq hK s).2
  have mul : ∀ᶠ m in NatHyperfilter, ∀ a b : K.G, f m (toAbsoluteGalois p (a * b).1) = f m (toAbsoluteGalois p a) * f m (toAbsoluteGalois p b) := los fun a => los fun b => by
    filter_upwards [hf a, hf b, hf (a * b)] with m x y z
    rw [x, y, ← map_mul, ← map_mul]; exact z
  obtain ⟨q', e⟩ := (mul.mono fun m h => (⟨.mk' _ h, fun _ => rfl⟩ : ∃ k : K.G →* Q, ∀ g, k g = f m (toAbsoluteGalois p g))).choice
  have unr : ∀ᶠ m in NatHyperfilter, ∀ v, Place.ofQ p v ∉ S' m → ∀ a : K.G, toAbsoluteGalois p a ∈ v.I → f m (toAbsoluteGalois p a) = 1 := los_eventually_forall fun v n => los_eventually_forall fun a k => by
    rw [Ultrafilter.eventually_not, ← st.set] at n
    exact (hf a).mono fun m e => e.trans (h.2 _ ⟨_, n, Z.ofSeq_mem_I k⟩)
  refine ⟨q', fun s => (e.and (hf s)).mono fun m h => (h.1 _).trans h.2, ?_⟩
  filter_upwards [e, unr] with m e unr
  refine ⟨funext e ▸ (lc m).comp_continuous ((map_continuous (toAbsoluteGalois p)).comp continuous_subtype_val), fun g ⟨w, n, k⟩ => (e g).trans ?_⟩
  by_cases h : w.IsFixed
  · obtain ⟨v, -, ⟨x, hx, e⟩, -, hI, -⟩ := h.exists_qPlace
    exact unr v (fun h => n (e ▸ (S' m).isLevel.stable x (hK x hx) _ h)) _ (hI.1 k)
  · rw [Place.IsMoving.toAbsoluteGalois_eq_one_of_mem_inertia h k]; simpa using (e 1).symm

omit hK st in
variable (S) in
theorem primeSet : IsPrimeSet K.G (tames S) := S.isLevel.1.diff (isLevel_pPlaces _).stable

theorem exists_reps : ∃ (n : ℕ) (v : Fin n → ℕ → QPlace), IsReps K.G (tames S) (fun i => .ofSeq p (v i)) ∧
    ∀ᶠ m in NatHyperfilter, IsReps K.G (tames (S' m)) fun i => .ofQ p (v i m) := by
  obtain ⟨n, w, hw⟩ := (primeSet S).exists_reps
  choose v hv using fun i => Z.exists_ofSeq_mem_prime K.K (w i)
  have R : IsReps K.G (tames S) fun i => .ofSeq p (v i) := by
    choose g m e using hv
    simp only [← e]
    exact ⟨fun i => (primeSet S).1 _ (m i) _ (hw.mem i),
      fun z h => (hw.surj z h).imp fun i ⟨x, k, e⟩ => ⟨x * (g i)⁻¹, mul_mem k (inv_mem (m i)), by simpa [mul_smul]⟩,
      fun i j x k e => hw.inj i j ((g j)⁻¹ * x * g i) (mul_mem (mul_mem (inv_mem (m j)) k) (m i)) (by simp [mul_smul, e])⟩
  have pp (v) : Place.ofSeq p v ∈ pPlaces p ↔ ∀ᶠ m in NatHyperfilter, (v m).char = p := (Place.char_ofSeq v).congr_left.trans Germ.coe_eq
  have set (v) : Place.ofSeq p v ∈ tames S ↔ ∀ᶠ m in NatHyperfilter, Place.ofQ p (v m) ∈ tames (S' m) :=
    ((st.set v).and (by simp only [Place.ofQ, pp, eventually_const, Ultrafilter.eventually_not])).trans eventually_and.symm
  have F : Z.IsFieldSeq K.K.toSubgroup fun _ => K.G.comap (ofAbsGaloisRat p) := fun _ => ofSeq_mem hK
  have pr (v w) : (∃ g ∈ K.G, g • Place.ofSeq p v = .ofSeq p w) ↔ ∀ᶠ m in NatHyperfilter, ∃ g ∈ K.G, g • Place.ofQ p (v m) = .ofQ p (w m) :=
    (F.prime v w).trans (eventually_congr (.of_forall fun m => ((F.prime (fun _ => v m) fun _ => w m).trans eventually_const).symm))
  have surj : ∀ᶠ m in NatHyperfilter, ∀ u, Place.ofQ p u ∈ tames (S' m) → ∃ i, ∃ g ∈ K.G, g • Place.ofQ p (v i m) = .ofQ p u :=
    los_eventually_forall fun u h => (R.surj _ ((set u).2 h)).elim fun i h => ((pr _ _).1 h).mono fun _ h => ⟨i, h⟩
  have inj : ∀ᶠ m in NatHyperfilter, ∀ i j, (∃ g ∈ K.G, g • Place.ofQ p (v i m) = .ofQ p (v j m)) → i = j :=
    eventually_all.2 fun i => eventually_all.2 fun j => los_eventually_imp fun h => ((pr _ _).2 h).elim fun g h => .of_forall fun _ => R.inj i j g h.1 h.2
  refine ⟨n, v, R, ?_⟩
  filter_upwards [eventually_all.2 fun i => (set _).1 (R.mem i), surj, inj] with m mem surj inj
  refine ⟨mem, fun z h => ?_, fun i j g k e => inj i j ⟨g, k, e⟩⟩
  obtain ⟨u, -, ⟨x, hx, rfl⟩, -⟩ := ((fseq hK st).isFixed m z h.1).exists_qPlace
  obtain ⟨i, g, k, e⟩ := surj u (by simpa using (primeSet (S' m)).1 _ (inv_mem (hK x hx)) _ h)
  exact ⟨i, x * g, mul_mem (hK x hx) k, by rw [mul_smul, e]⟩

theorem exists_univ {r'} (h : Nice S.set r) (lim : Tends hK r' r) (h' : ∀ᶠ m in NatHyperfilter, Nice (S' m).set (r' m)) (e : ℕ) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (q : K.G →* Q) (q' ψ : _), Tends hK q' q ∧ Univ S.set (p ^ e) r q ψ ∧
      ∀ᶠ m in NatHyperfilter, Univ (S' m).set (p ^ e) (r' m) (q' m) ψ := by
  obtain ⟨L, le, hL⟩ := exists_field h.1
  obtain ⟨Q, _, fin, q, surj, nice, ker⟩ : ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (q : K.G →* Q), Surjective q ∧ Nice S.set q ∧
      ∀ g, q g = 1 → g.1 ∈ L.toSubgroup ∧ ∀ F : Cl L.toSubgroup S.set →ₜ* Tor (p ^ e), F (cl _ _ g.1) = 1 := by
    let K' : Fld E := ⟨L, K.odd, fun _ m => K.le (le m), fun g m => K.mu g (le m)⟩
    let T : K'.Lev := ⟨S.set, S.isLevel.1.mono le, S.isLevel.2⟩
    have zf {K : Fld E} (T : K.Lev) : IsFiniteZpModule p T.LevelClassGroup := inferInstance
    have : IsFiniteZpModule p (Cl L.toSubgroup S.set) := zf T
    let U : OpenSubgroup (Cl L.toSubgroup S.set) := ⟨_, IsFiniteZpModule.isOpen_range_pow _ e⟩
    let N := (FixedSeq.classField U).toSubgroup.subgroupOf K.G
    have o : IsOpen (N : Set K.G) := (FixedSeq.classField U).isOpen.preimage continuous_subtype_val
    have := N.quotient_finite_of_isOpen o
    have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have := QuotientGroup.discreteTopology (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (N.normalCore_isClosed (N.isClosed_of_isOpen o)))
    refine ⟨K.G ⧸ N.normalCore, inferInstance, inferInstance, QuotientGroup.mk' _, QuotientGroup.mk_surjective,
      ⟨(IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk, fun g ⟨w, n, m⟩ => (QuotientGroup.eq_one_iff g).2 fun x => ?_⟩, fun g k => ?_⟩
    · replace n : x.1 • w ∉ S.set := fun k => n (by simpa using S.isLevel.stable _ (inv_mem x.2) _ k)
      replace m : (x * g * x⁻¹).1 ∈ (x.1 • w).I := by simpa [Place.mem_I_smul, mul_assoc]
      exact FixedSeq.unram_classField U _ n ⟨m, (hL (x * g * x⁻¹)).2 (h.2 _ ⟨_, n, m⟩)⟩
    obtain ⟨m, x, hx⟩ := (FixedSeq.mem_classField (U := U) (g := g)).1 (N.normalCore_le ((QuotientGroup.eq_one_iff g).1 k))
    exact ⟨m, fun F => hx ▸ (map_pow F x _).trans (Tor.pow _)⟩
  obtain ⟨ψ, hψ⟩ := (factorsThrough_iff (f := q) r).1 fun a b k => r.eq_iff.2 ((hL _).1 (ker _ (q.eq_iff.1 k)).1)
  obtain ⟨q', ql, nice'⟩ := descend hK st nice
  refine ⟨Q, _, fin, q, q', ψ, ql, ⟨nice, surj, congrFun hψ, fun g k c t => ?_⟩, ?_⟩
  · obtain ⟨F, hF⟩ := exists_hom le hL t
    rw [← hF g (ker g k).1, (ker g k).2]
  have a : ∀ᶠ m in NatHyperfilter, Surjective (q' m) := eventually_all.2 <| surj.forall.2 fun g => by
    obtain ⟨L, le, hL⟩ := exists_field nice.1
    obtain ⟨s, k⟩ := LimitField.exists_ofSeq L g
    obtain ⟨t, e, -⟩ := exists_seq hK ((mul_mem_cancel_left (inv_mem g.2)).1 (le k))
    exact (ql t).mono fun m h => ⟨t m, h.trans (q.eq_iff.2 ((hL _).1 (by rwa [← e] at k)))⟩
  have b : ∀ᶠ m in NatHyperfilter, ∀ g, r' m g = ψ (q' m g) := los fun s => by
    filter_upwards [lim s, ql s] with m x y
    rw [x, y, hψ]; rfl
  have c : ∀ᶠ m in NatHyperfilter, ∀ g, q' m g = 1 → ∀ c : K.G → Tor (p ^ e), Test (S' m).set (r' m) c → c g = 1 := by
    have (m : ℕ) : ∃ L : LimitField p, L.toSubgroup ≤ K.G ∧ IsFixedField L.toSubgroup ∧
        (Nice (S' m).set (r' m) → ∀ g : K.G, g.1 ∈ L.toSubgroup ↔ r' m g = 1) := by
      by_cases k : Nice (S' m).set (r' m)
      exacts [by simpa only [k, true_imp_iff] using fixed_field hK st k, ⟨K.K, le_rfl, hK, (absurd · k)⟩]
    choose L' le' fix hL' using this
    have fld (t) : (seq hK t).1 ∈ L.toSubgroup ↔ ∀ᶠ m in NatHyperfilter, (t m).1 ∈ (L' m).toSubgroup :=
      eventually_const.symm.trans (eventually_congr ((h'.and (lim t)).mono fun m k => by rw [hL, hL' m k.1, k.2]))
    let X : FixedSeq L S.set := ⟨(S.isLevel.1.mono le).1, L', fun m => (S' m).set, fix, fun m => ((S' m).isLevel.1.mono (le' m)).1, st.bdd, fun s => by
      by_cases k : ofSeq p s ∈ K.G
      · obtain ⟨t, e, ht⟩ := exists_seq hK k
        rw [← e, fld]; exact eventually_congr (ht.mono fun m e => by rw [e])
      · exact iff_of_false (fun m => k (le m)) fun x => k ((ofSeq_mem hK).2 (x.mono fun m x => le' m x)), st.set⟩
    refine los_eventually_forall fun s hs => los_eventually_forall fun c hc => ?_
    obtain ⟨_, x, y⟩ := (hs.and (ql s)).exists
    obtain ⟨mem, one⟩ := ker _ (y.symm.trans x)
    obtain ⟨f, hf⟩ := Filter.skolem.1 ((h'.and hc).mono fun m k => exists_hom (le' m) (hL' m k.1) k.2)
    obtain ⟨F, hF⟩ := X.exists_lim ⟨e, Tor.pow⟩ f
    filter_upwards [hF _ mem, hf, (fld s).1 mem] with m x y z
    rw [← y _ z, cl_of_mem z]; exact (congrArg (f m) (X.proPClassGroup_ofAbsGaloisRat (m := m) ⟨_, z⟩).symm).trans (x.trans (one F))
  filter_upwards [nice', a, b, c] with m using .mk

end ArtinAllFields.EF.MC.DeterminantLimit.GaloisLimit
