import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.StageDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicTwists
noncomputable section
namespace ArtinSoluble.L.Fam
open IsLocalRing Filter Ultra Topology
open Z (Form IsFieldSeq IsSetSeq)
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {V : Values B W} {L L₁ : LimitField p}
  [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] {S T : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] {A A₁ : Type}
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [IsAdicComplete (maximalIdeal A) A]
  [CommRing A₁] [IsLocalRing A₁] [IsNoetherianRing A₁] [PComplete p A₁] [IsAdicComplete (maximalIdeal A₁) A₁] {ν : Ch L}

namespace LimitFieldTwists

variable (L S) in
def kernelClassSubgroup : Subgroup (Cl L.toSubgroup S) := ((toAbsoluteGalois p).toMonoidHom.comp L.toSubgroup.subtype).ker.map (toCl _ S).toMonoidHom

theorem isClosed_mov_classGroup : IsClosed (kernelClassSubgroup L S : Set (Cl L.toSubgroup S)) :=
  ((isClosed_singleton.preimage (f := fun x : L.toSubgroup => toAbsoluteGalois p x) (by fun_prop)).isCompact.image (toCl _ S).continuous).isClosed

def red (U : OpenSubgroup (Cl L.toSubgroup S)) : L.toSubgroup →* _ ⧸ U.toSubgroup := (QuotientGroup.mk' _).comp (toCl _ S).toMonoidHom

theorem lc_red (U : OpenSubgroup (Cl L.toSubgroup S)) : IsLocallyConstant (red U) :=
  have := QuotientGroup.discreteTopology U.isOpen
  (IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp (toCl _ S).continuous)

theorem exists_rho {G T} (hG : IsFieldSeq L.toSubgroup G) (hT : IsSetSeq S T) (U : OpenSubgroup (Cl L.toSubgroup S)) {f : ℕ → GQ → _ ⧸ U.toSubgroup}
    (lc : ∀ m, IsLocallyConstant (f m)) (ap : App (red U) f) : ∀ᶠ m in NatHyperfilter, ∃ ρ : GQ → Cl L.toSubgroup S,
      Z.IsChar (G m) (T m) (fun g => (ρ g : _ ⧸ kernelClassSubgroup L S ⊓ U.toSubgroup)) ∧ (∀ g ∈ G m, ↑(ρ g) = f m g) ∧
      (∀ x : L.toSubgroup, toAbsoluteGalois p x ∈ G m → (ρ (toAbsoluteGalois p x))⁻¹ * toCl _ S x ∈ kernelClassSubgroup L S) ∧
      ∀ g ∈ G m, ∀ x : L.toSubgroup, g = toAbsoluteGalois p x → f m g = red U x → (ρ g : _ ⧸ kernelClassSubgroup L S ⊓ U.toSubgroup) = toCl _ S x := by
  have ex : ∀ᶠ m in NatHyperfilter, ∀ g ∈ G m, ∃ x : L.toSubgroup, toAbsoluteGalois p x = g ∧ red U x = f m g := Z.los_eventually_forall fun s m => by
    rw [← hG] at m
    filter_upwards [ap s m, near (s := s) ((L.isOpen.isOpenMap_subtype_val _ (lc_red U {red U ⟨_, m⟩})).eventually_mem ⟨⟨_, m⟩, rfl, rfl⟩)]
    rintro m a ⟨_, ⟨x, b, rfl⟩, c⟩; exact ⟨x, c, Eq.trans b a.symm⟩
  have unr : ∀ᶠ m in NatHyperfilter, ∀ v ∉ T m, ∀ g ∈ G m, g ∈ v.I → f m g = 1 ∧ ∃ x : L.toSubgroup, g = toAbsoluteGalois p x ∧ toCl _ S x = 1 :=
    Z.los_eventually_forall fun v n => Z.los_eventually_forall fun s m => Z.los_eventually_imp fun I => by
      rw [← hG] at m; rw [← hT.not_mem] at n
      refine .and ((ap s m).mono fun _ e => e.trans (congrArg QuotientGroup.mk (toCl_inertia n ⟨_, m⟩ (Z.ofSeq_mem_I I)))) ?_
      obtain t | k := moving_or m I
      · obtain ⟨R, hR, u⟩ := L.exists_level
        filter_upwards [t.eventually ((ae_out (L := ⊤) hR.toIsPrimeSet).and (ae_out (Fact.out : IsLevel L.toSubgroup S).toIsPrimeSet)), I] with m a I
        rw [← Place.ofAbsGaloisRat_mem_I_ofQ (p := p)] at I
        exact ⟨⟨_, u _ a.1 I⟩, by simp, toCl_inertia a.2 _ I⟩
      · exact k.mono fun _ ⟨x, y, a, e⟩ => ⟨_, e, by simp [toCl_inertia n x a]⟩
  filter_upwards [ex, unr, ap.mul hG, ap.eq 1 1 (map_one _)] with m ex unr mul one
  choose! x x1 x2 using ex
  have mv : ∀ y : L.toSubgroup, toAbsoluteGalois p y ∈ G m → (toCl _ S (x (toAbsoluteGalois p y)))⁻¹ * toCl _ S y ∈ kernelClassSubgroup L S := fun y k =>
    ⟨(x (toAbsoluteGalois p y))⁻¹ * y, by simp [x1 _ k], by simp⟩
  have key : ∀ g ∈ G m, ∀ y : L.toSubgroup, g = toAbsoluteGalois p y → f m g = red U y → (toCl _ S (x g) : _ ⧸ kernelClassSubgroup L S ⊓ U.toSubgroup) = toCl _ S y := by
    rintro _ k y rfl e; exact QuotientGroup.eq.2 ⟨mv y k, QuotientGroup.eq.1 ((x2 _ k).trans e)⟩
  refine ⟨fun g => toCl _ S (x g), ⟨continuousOn_iff_isClosed.2 fun C hC => ?_, key 1 (one_mem _) 1 (by simp) one,
    fun a ha b hb => key _ (mul_mem ha hb) (x a * x b) (by simp [x1, ha, hb]) (by simp [x2, mul, ha, hb]), fun v n g k I => ?_⟩, x2, mv, key⟩
  · have c : Continuous fun x : L.toSubgroup => toAbsoluteGalois p x := by fun_prop
    have := QuotientGroup.discreteTopology U.isOpen
    refine ⟨_, (((isClosed_eq ((lc m).continuous.comp c) (lc_red U).continuous).inter
      (hC.preimage (QuotientGroup.continuous_mk.comp (toCl _ S).continuous))).isCompact.image c).isClosed, Set.ext fun g => and_congr_left fun k =>
        ⟨fun h => ⟨x g, ⟨by simp [x1 g k, x2 g k], h⟩, x1 g k⟩, ?_⟩⟩
    rintro ⟨y, a, rfl⟩; exact Set.mem_of_eq_of_mem (s := C) (key _ k y rfl a.1) a.2
  · obtain ⟨a, y, b, c⟩ := unr v n g k I
    exact (key g k y b (by simp [a, red, c])).trans (congrArg _ c)

end LimitFieldTwists

open LimitFieldTwists in
set_option maxHeartbeats 1000000 in
variable (B W S) in
theorem exists_approx (hν : IsFix ν) {S₀ : Set (Place p)} (h : IsLevel L.toSubgroup S₀) (bnd : Subgroup GQ → Set QPlace → ℕ) :
    ∃ st : ℕ → Stage B ν S, Approx W st S₀ ∧ ∀ᶠ m in NatHyperfilter, (st m).Big bnd := by
  obtain ⟨F, _, hF⟩ := ArtinSoluble.C.Zeta.LimitFieldCharacters.exists_fields L
  have hS : IsLevel L.toSubgroup S := Fact.out
  have ov := ‹B.Over L.toSubgroup›
  obtain ⟨T, hT⟩ := hF.exists_setSeq hS.toIsPrimeSet
  obtain ⟨T₀, hT₀⟩ := hF.exists_setSeq h.toIsPrimeSet
  obtain ⟨ν', aν, lν⟩ := exists_app B hν.fin
  choose γ hγ using fun v : B.PrimesAboveP L => L.exists_ofSeq v.emb
  let U : ℕ → OpenSubgroup (Cl L.toSubgroup S) := fun n => ⟨_, IsFiniteZpModule.isOpen_range_pow _ n⟩
  have anti : Antitone U := antitone_nat_of_succ_le fun n => by rintro _ ⟨g, rfl⟩; exact ⟨g ^ p, (pow_mul' g _ _).symm⟩
  have small : ∀ s ∈ 𝓝 1, ∃ n, ∀ x ∈ U n, x ∈ s := fun s m => by
    obtain ⟨V, hV⟩ := IsFiniteZpModule.exists_openSubgroup m
    exact (IsFiniteZpModule.exists_pow_mem V).imp fun n a => by rintro _ ⟨g, rfl⟩; exact hV (a g)
  choose f lf af using fun n => Z.exists_locallyConstant_seq (lc_red (U n))
  have rg : ∀ᶠ m in NatHyperfilter, ∀ x ∈ (F m).fixingSubgroup, ∃ y, ν' m x = ν y := Z.los_eventually_forall fun s m => (aν s ((hF s).2 m)).mono fun _ e => ⟨_, e⟩
  obtain ⟨st, hst⟩ := diagonal (P := fun n m (st : Stage B ν S) => (st.N ≤ kernelClassSubgroup L S ⊓ (U n).toSubgroup ∧
      (∀ t, (edge B L S).γ⁻¹ * st.ρ (st.φ t) ∈ U n) ∧ ∀ g ∈ st.G, ↑(st.ρ g) = f n m g) ∧
      st.G = (F m).fixingSubgroup ∧ st.T = T m ∧ st.ν' = ν' m ∧ st.g = (γ · m) ∧ (∀ t, st.q t ∉ T₀ m) ∧ st.Big bnd ∧
      ∀ x : L.toSubgroup, toAbsoluteGalois p x ∈ st.G → (st.ρ (toAbsoluteGalois p x))⁻¹ * toCl _ S x ∈ kernelClassSubgroup L S) fun n => by
    obtain ⟨e, he⟩ := hν.inertia
    have ine : ∀ᶠ m in NatHyperfilter, ∀ v : QPlace, ∀ x ∈ (F m).fixingSubgroup, x ∈ v.I → ν' m x ^ p ^ e = 1 := Z.los fun v => Z.los_eventually_forall fun s m => Z.los_eventually_imp fun I =>
      (aν s ((hF s).2 m)).mono fun _ e => by rw [e]; exact congrArg Units.val (he _ _ (Z.ofSeq_mem_I I))
    have down : ∀ᶠ m in NatHyperfilter, ∀ j ∈ Set.Iic n, ∀ g ∈ (F m).fixingSubgroup, ∀ x : Cl L.toSubgroup S, ↑x = f n m g → ↑x = f j m g :=
      (Set.finite_Iic n).eventually_all.2 fun j l => Z.los_eventually_forall fun s m => by
        filter_upwards [af n s ((hF s).2 m), af j s ((hF s).2 m)] with m a b x e using (QuotientGroup.eq.2 (anti l (QuotientGroup.eq.1 (e.trans a)))).trans b.symm
    obtain ⟨y, ey⟩ : ∃ y, toCl L.toSubgroup S y = (edge B L S).γ := QuotientGroup.mk_surjective _
    obtain ⟨s, ⟨z, ms⟩, (es : red _ _ = _), (rfl : z = _)⟩ := (denseRange_ofSeq p).exists_mem_open
      (L.isOpen.isOpenMap_subtype_val _ (lc_red (U n) {red (U n) y})) ⟨_, y, rfl, rfl⟩
    filter_upwards [ae_le B hF, isLev_seq hS hF hT, hT₀.isFinPl hF h.toIsPrimeSet, eventually_all.2 fun v => near_coset (hγ v),
      eventually_all.2 fun v => dec_mem B hF (hγ v),
      dec_rep (γ := γ) hF fun v => (B.pr_eq_iff_exists_mul.2 ⟨1, _, hγ v, by simp⟩).symm.trans v.emb_spec.2, exists_rho hF hT (U n) (lf n) (af n),
      eventually_all.2 fun v => App.dec (af n) (lc_red (U n)) B (hγ v),
      eventually_all.2 fun v => App.dec (f := (Units.coeHom _).comp ν.toMonoidHom) aν (LimitFieldTwists.lc hν.fin) B (hγ v), lν.alg _ hF, rg, ine,
      eventually_imp_distrib_left.2 (lν.isChar hF hT hS.pPlaces_subset), down, af n s ms, (hF s).1 ms]
      with m le lev lev₀ nr grp rep ⟨ρ, ch, ρf, ρm, ρe⟩ floc νloc alg rg ine unr down fs sm
    choose x ex using nr
    have o := (F m).fixingSubgroup_isOpen.eventually_mem (one_mem _)
    obtain ⟨k, k0, pw⟩ := LimitFieldTwists.exists_pow hν.fin
    obtain ⟨O, hO, oO, O1⟩ := eventually_nhds_iff.1 (o.and ((roots_eq (a := ν' m) (b := fun _ => 1) 1 (by
        simpa [alg.isChar.one] using (alg.isChar.cont.continuousAt o).tendsto) tendsto_const_nhds k0
      (o.mono fun g h => (rg g h).elim fun _ e => by rw [e, pw, one_pow])).and
      ((Continuous.tendsto' (f := fun g => s m * g⁻¹) (by fun_prop) 1 (s m) (by simp)).eventually ((lf n m).eventually_eq _))))
    obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oO O1
    obtain ⟨b, hb⟩ := ((lev.1.finite.union lev₀.finite).insert (bnd (F m).fixingSubgroup (T m))).bddAbove
    choose q big qI qφ using ArtinSoluble.GQ.chebotarev (U := V.toSubgroup) V.isOpen (s m)
    choose φ hφ using fun b => (q b).exists_isFrob
    have good := fun b => hO _ (hV (qφ b _ (hφ b)))
    have φm : ∀ b, φ b ∈ (F m).fixingSubgroup := fun b => inv_mem_iff.1 ((Subgroup.mul_mem_cancel_right _ sm).1 (good b).1)
    let c := fun t : Bool => cond t (q b).char b
    have lt : ∀ t, b < (q (c t)).char := Bool.rec (big _) ((big _).trans (big _))
    have cos : ∀ (H : Subgroup GQ) v, toAbsoluteGalois p (x v) ∈ H → (γ v m ∈ H ↔ toAbsoluteGalois p v.emb ∈ H) := fun H v k => by rw [ex, map_mul, mul_mem_cancel_right k]
    refine ⟨{
      K := F m, le_E := le.1, le_E₀ := le.2, T := T m, lev, g := (γ · m), grp, rep, N := kernelClassSubgroup L S ⊓ (U n).toSubgroup, ρ, isChar := ch
      g_E₀ := fun v => (cos B.F₀.fixingSubgroup v (ov.le_E₀ (x v).2)).2 v.emb_mem
      g_sign := fun v => by
        have : ofAbsGaloisRat p (γ v m) ∈ B.LimitFieldOfE ↔ v.emb ∈ B.LimitFieldOfE := .trans (show toAbsoluteGalois p _ ∈ B.E.toSubgroup ↔ _ by simp) (cos B.E v (ov.le_E (x v).2))
        unfold Base.sign
        by_cases k : v.emb ∈ B.LimitFieldOfE
        exacts [by rw [if_pos k, if_pos (this.2 k)], by rw [if_neg k, if_neg (mt this.1 k)]]
      closed := isClosed_mov_classGroup.inter (U n).isClosed
      ell_N := by
        rintro _ ⟨⟨g, e : toAbsoluteGalois p g = 1, rfl⟩, -⟩
        have l := (B.hasEll_cl (L := L) hS.pPlaces_subset).ellOn_apply
        refine (l g).trans ?_
        rw [← B.ell_fixed, e, map_one]; exact (l 1).symm.trans (by simp)
      ρ_loc := fun v s h => by
        have : decompositionEmbedding₂ B (γ v m) s = toAbsoluteGalois p ((x v)⁻¹ * ⟨_, h⟩ * x v).1 := by
          change _ = toAbsoluteGalois p ((x v).1⁻¹ * (v.emb⁻¹ * B.dec₀ s * v.emb) * x v); simp [decompositionEmbedding₂, ex, mul_assoc]
        exact (ρe _ ((grp v s).2 h) _ this (by rw [floc v s ⟨_, h⟩ rfl]; simp)).trans (by simp)
      ν' := ν' m, isChar' := alg.isChar, ν_loc := fun v s h => νloc v s ⟨_, h⟩ rfl, ν_range := rg, ν_inertia := ⟨e, ine⟩, ν_unr := unr
      q := q ∘ c, φ := φ ∘ c, φ_mem := fun _ => φm _, frob := fun _ => hφ _, q_ne := (big _).ne
      q_good := fun t v e => ⟨fun k => (lt t).not_ge (hb (.inr (.inl ⟨v, k, e⟩))), fun g k => (hO g (hV (qI _ v e k))).imp_right And.left⟩ },
      fun j l => ⟨⟨inf_le_inf_left _ (anti l), fun t => ?_, fun g k => down j l g k _ (ρf g k)⟩, rfl, rfl, rfl, rfl,
        fun t k => (lt t).not_ge (hb (.inr (.inr ⟨_, k, rfl⟩))), fun t => (hb (.inl rfl)).trans_lt (lt t), ρm⟩⟩
    have : f n m (φ (c t)) = f n m (s m) := by simpa using (good (c t)).2.2
    rw [← ey]; exact anti l (QuotientGroup.eq.1 ((ρf _ (φm _)).trans (this.trans (fs.trans es))).symm)
  simp only [eventually_and, forall_and, forall_const] at hst
  obtain ⟨⟨sN, sφ, sρ⟩, sG, sT, sν, sg, sq, big, sM⟩ := hst
  have field : IsFieldSeq L.toSubgroup fun m => (st m).G := fun s => (hF s).trans (eventually_congr (sG.mono fun _ e => by simp only [e]))
  have tend : ∀ {u : ℕ → _} {x}, (∀ n, ∀ᶠ m in NatHyperfilter, x⁻¹ * u m ∈ U n) → Tendsto u NatHyperfilter (𝓝 x) := fun {u x} k => by
    simpa using Tendsto.const_mul (f := fun m => x⁻¹ * u m) x (show Tendsto _ NatHyperfilter (𝓝 1) from fun s m => (small s m).elim fun n a => (k n).mono fun _ => a _)
  have sm : ∀ s ∈ 𝓝 1, ∀ᶠ m in NatHyperfilter, ∀ x ∈ (st m).N, x ∈ s := fun s m => (small s m).elim fun n a => (sN n).mono fun _ l x k => a x (l k).2
  have lift : ∀ χ χ' k, IsLift B (tw ν χ) χ' k → ∀ᶠ m in NatHyperfilter, (∀ x ∈ (st m).N, χ x = 1) ∧ Set.EqOn ((st m).tw χ) (χ' m) (st m).G := fun χ χ' k l => by
    have et : ∀ x, (tw ν χ x).1 = ν x * χ (toCl _ S x) := fun _ => rfl
    obtain ⟨n, n0, pν, pχ⟩ : ∃ n > 0, (∀ x, (ν x).1 ^ n = 1) ∧ ∀ x ∈ kernelClassSubgroup L S, (χ x).1 ^ n = 1 := by
      obtain ⟨a, a0, pa⟩ := LimitFieldTwists.exists_pow hν.fin
      obtain ⟨b, b0, pb⟩ := l.pow
      obtain ⟨m, w, pb⟩ := ((l.alg _ hF).and (pb _ hF)).exists
      refine ⟨a * b, mul_pos a0 b0, by simp [pow_mul, pa], ?_⟩
      rintro _ ⟨g, e : toAbsoluteGalois p g = 1, rfl⟩
      have := congrArg (· ^ a) (pb g (e ▸ one_mem _)).symm
      simpa [e, w.isChar.one, et, mul_pow, pow_right_comm _ b a, pa, pow_mul] using this
    have c := Units.continuous_val.comp (map_continuous χ)
    refine .and ?_ ((l.eqOn (ψ' := fun m => (st m).tw χ) field (fun s m => (((lν.lim s m).congr' (sν.mono fun _ e => congrFun e.symm _))).mul
      ((c.tendsto (toCl _ S ⟨_, m⟩)).comp (tend fun n => ?_))) n0 ?_).mono fun _ => .symm)
    · filter_upwards [sm _ (c.tendsto' 1 1 (by simp) (near_one n0)), sN 0] with m a b x k using Units.ext (a x k (pχ x (b k).1))
    · filter_upwards [sρ n, af n s m, (field s).1 m] with m a b c using QuotientGroup.eq.1 ((a _ c).trans b).symm
    · filter_upwards [sM, sν, sG, rg] with m a b c d x k
      obtain ⟨y, e⟩ := d _ (c.le k)
      simpa [Stage.tw, et, b, e, mul_pow, pν, inv_mul_eq_one₀] using pχ _ (a x k)
  refine ⟨st, ⟨field, fun v => (hT v).trans (eventually_congr (sT.mono fun _ e => by simp only [e])), fun V => sm _ V.mem_nhds_one,
    eventually_all.2 fun t => ?_, lift, fun π S₁ C hπ => eventually_all.2 fun v => ?_, fun t => (hT₀.not_mem _).2 (sq.mono fun _ a => a t),
    fun t => tend fun n => (sφ n).mono fun _ a => a t⟩, big⟩
  · obtain ⟨δ, _, -, _, _, -, pr⟩ := exists_isCriticalTwistSequence B W L S
    obtain ⟨χ', k, l, cr, -⟩ := pr t 0
    replace l : IsLift B (tw ν (δ t 0)) (ν' * χ') k := by simpa [tw] using lν.mul l
    filter_upwards [lift _ _ _ l, l.alg _ field] with m a w
    refine ⟨δ t 0, fun ξ f z => ⟨fun x k => by simp [a.1 x k, z x k], k, ?_, cr⟩⟩
    let j := (Units.coeHom _).comp (QuotientGroup.lift (st m).N ξ.toMonoidHom z)
    have c : Continuous j := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (Units.continuous_val.comp ξ.continuous)
    have ch := (st m).isChar
    have : HasWt B (st m).G (fun g => j ((st m).ρ g)) 0 := (hasWt_zero_iff (st m).le_E (st m).K.fixingSubgroup_isOpen).2
      ⟨⟨c.comp_continuousOn ch.cont, by rw [ch.one, map_one], fun a ha b hb => by rw [ch.mul a ha b hb, map_mul], by simp⟩,
        (LimitFieldTwists.exists_pow f).imp fun _ a => ⟨a.1, fun _ _ => a.2 _⟩⟩
    exact add_zero k ▸ ((w.congr a.2).mul (st m).le_E this).congr fun g _ => (mul_assoc ..).symm
  · obtain ⟨ω, l, cc⟩ := hπ.cen_spec
    have fin := hπ.isFix_cen.fin
    filter_upwards [cc, sg, dec_mem B hπ.field (hγ v),
      App.dec (f := (Units.coeHom _).comp (cen B L π).toMonoidHom) (l.eventually_eq fin) (LimitFieldTwists.lc fin) B (hγ v)] with m cc eg mem loc
    have e : ∀ u, (B.comp v.emb (cen B L π) u).1 = ω m (decompositionEmbedding₂ B (γ v m) (art v.K u)) := fun u => (loc (art v.K u) (B.loc L v.emb (art v.K u)) rfl).symm
    obtain ⟨ω', cc', e'⟩ := Classical.epsilon_spec (p := fun ϰ : Chars v.Kˣ ℂ_[p] => ∃ ω, IsCC B (π m) ω ∧ ∀ u, (ϰ u : ℂ_[p]) = ω (decompositionEmbedding₂ B (γ v m) (art v.K u)))
      ⟨_, _, cc, e⟩
    rw [Stage.cen, eg]
    exact DFunLike.ext _ _ fun u => Units.ext ((e' u).trans ((cc_unique cc' cc _ ((mem _).2 (B.loc L v.emb (art v.K u)).2)).trans (e u).symm))

end ArtinSoluble.L.Fam
