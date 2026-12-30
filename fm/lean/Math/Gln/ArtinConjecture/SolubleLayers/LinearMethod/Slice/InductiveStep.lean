import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Domination
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.ArcPolynomials
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.FreeVariation
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open Function Charts
open G (Spec Full SkewPair polys rk deg Distinct)
open G.Can (BundledLayer Case Ker)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O O' ι κ σ : Type} [CommRing O] [CommRing O']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {M : Meas X} {Q : Finset D.Probe}

theorem SliceInductiveStep.exists_free (hM : M.Laws) (am : M.Ample) {B L : BundledLayer D.toR} (st : G.Step D.toR B.U L.U) (s : (⊤ : D.Layer).Splits Q) (t) :
    ∃ (y : Gen X) (n : ℕ) (z : Fin n → Marked p), y.x.Anti ∧ UnramOutside D.K L.U y.x.T.S ∧
      (∀ i, ∀ w ∈ (pairs D z i).w.prime D.K, w.Split D.K B.U ∧ ∀ φ, w.IsFrob B.U φ → φ ∉ L.U) ∧
      ∀ (β : Type) [Finite β] (b : β → y.Ω), ∃ (v : _) (A : Arc M y z v), (M.sys t false .K).val (A.x.to .K 1) ≠ 0 ∧
        ∀ (y' : Gen X) (S : G.TwistRankBound.Sp y'.Ω A.Ω) (a : Finset Q → y'.Ω) (c : β → y'.Ω), (∀ J, S.R (a J) (M.BaseFieldPolynomials false A.x Q t J)) →
          (∀ i, ∃ m, S.R (c i) m ∧ A.S.R m (b i)) → ∃ c' : β → y'.Ω, Free a c c' := by
  obtain ⟨T, -, un⟩ := exists_sliceModulus_unramOutside ⊥ L
  obtain ⟨n, hn⟩ : ∃ n, 8 * Fintype.card Q ^ 2 ≤ Fintype.card (Fin n) := ⟨_, (Fintype.card_fin _).ge⟩
  obtain ⟨z, pr, ln, hz⟩ := exists_pairs (P := fun v => v.Split D.K B.U ∧ v.I ≤ L.U ∧ deg B.U L.U v ≠ 1) (fun F h => by
    obtain ⟨z, l, k⟩ := G.exists_new_split_hubs B.is L.is st h Unit
    obtain ⟨a, b, c, d⟩ := k (.inl ())
    exact ⟨_, b, (l _ st.2 le_rfl).line _, a, c, (l _ st.2 le_rfl).unram _, d ▸ (BundledLayer.step_prime st).ne_one⟩) T n
  obtain ⟨y, le, an, r, ps, -, full⟩ := am T Q _ z s pr ln
  refine ⟨y, n, z, an, fun w n => un w fun m => n (le m), ?_, fun β _ b => ?_⟩
  · rintro i _ ⟨g, m, rfl⟩
    obtain ⟨a, b, c⟩ : letI v := (pairs D z i).w; v.Split D.K B.U ∧ v.I ≤ L.U ∧ deg B.U L.U v ≠ 1 := by
      rcases i with i | i
      exacts [hz i, (hz i).imp ((G.Fld.nm_of_mem_Kc₂ D.conjugation_mem_conjugationFixedField).split (G.Fld.nm_c_of_isFld st.1)).2
        (.imp (G.PlaceDescent.I_le_smul st.2.conj_mem) ((G.Fld.nm_c_of_isFld st.1).deg (G.Fld.nm_c_of_isFld st.2)).trans_ne)]
    rw [← G.PlaceDescent.deg_smul (B.gal.conj_mem g m) (L.gal.conj_mem g m)] at c
    exact ⟨G.PlaceDescent.deg_eq_one.1 ((G.PlaceDescent.deg_smul ((BundledLayer.K D.toR).gal.conj_mem g m) (B.gal.conj_mem g m)).trans (G.PlaceDescent.deg_eq_one.2 a)),
      fun φ fr k => c (G.PlaceDescent.deg_eq_one.2 (fr.D_le L.U.isClosed (inf_le_left.trans (G.PlaceDescent.I_le_smul (L.gal.conj_mem g m) b)) k))⟩
  have two : (2 : y.V.κ) ≠ 0 := Ring.two_ne_zero (by rw [ringChar.eq _ p]; exact D.p_ne_two)
  obtain ⟨U, hU⟩ := G.exists_univ two (G.TwistRankBound.invol_sum (I := Q) (W := Fin n ⊕ Fin n) Sum.swap_swap) 0
  have d : Dense (y.V.inc ∘ (M.sys t false .K).poly y.x.tw (lines Q z)) := (dense_univ two hn hU t).lift
    ((Spec.of_hom y.V.inc y.V.red (by simp) _).trans ((full U ⟨hU.skew, hU.rank.trans (Nat.zero_le _)⟩).comp (Prod.mk t)))
  obtain ⟨v, ne, free⟩ := d.free b
  obtain ⟨A⟩ := exists_arc hM an r pr ps v
  have mv := A.moving s (SliceDominantTwists.atK s (an.thru Q) _) (fun _ => rfl) (.refl _) (fun i => iff_of_true rfl ⟨i, rfl⟩) t (by rw [SliceDominantTwists.to_K]; rfl) (u := anti v) rfl ne
  rw [show A.j ∘ (1 : 𝔾 p → y.V.O) = 1 from funext fun _ => A.j.map_one] at mv
  refine ⟨v, A, mv.1, fun y' S a c ha hc => Free.move (b' := b) fun N => .trans ?_ (free N)⟩
  obtain ⟨S', h⟩ := G.Can.sp_comp S A.S
  exact S'.spec (Sum.forall.2 ⟨fun J => h (ha J) (mv.2 J), fun i => let ⟨_, a, b⟩ := hc i; h a b⟩)

theorem SliceInductiveStep.step (hM : M.Laws) (am : M.Ample) {B L : BundledLayer D.toR} (st : G.Step D.toR B.U L.U) (s : (⊤ : D.Layer).Splits Q)
    {W : ι → PlaceAboveAuxiliaryPrime D} {W' : κ → PlaceAboveAuxiliaryPrime D} {π : κ → ι} (o : Above B.U L.U W W' π) (mem : ∀ i, (W i).1 ∈ Q) (t : Bool) :
    ∀ᶠ y : Gen X in big X, y.x.Thru Q → ∃ (I : Type) (_ : Fintype I) (b : I → Finset ι → y.Ω), (∀ s, b s ∅ = 1) ∧
      (∀ u : ι → y.Ω, letI v (i : ι) : y.Ω := deg B.U L.U (W i).w * u i
        G.ev (y.V.inc ∘ M.A t false (.of L) y.x 1 W') (u ∘ π) = G.ev (y.V.inc ∘ M.A t false (.of B) y.x 1 W) v * ∏ s, G.ev (b s) v) ∧
      ∃ c : _ → y.Ω, Free (y.V.inc ∘ M.BaseFieldPolynomials false y.x Q t) b.uncurry c := by
  obtain ⟨y₀, n, z, an, un, hub, ex⟩ := exists_free hM am st s t
  have th := fun i => an.thru Q _ (mem i)
  obtain ⟨a, b⟩ | e := st.degree
  · rw [show Fld.of B = .K from Fld.ext a, show Fld.of L = .Kω from Fld.ext b]
    rw [a, b] at o hub ⊢
    have h : At true .K y₀.x 1 W := ⟨fun _ => rfl, fun _ _ => inf_le_right, KuriharaNumbers.KuriharaLevel.isFin_one, th, o.lower⟩
    obtain ⟨v, A, ne, fin⟩ := ex (Unit × Finset ι) fun k => M.A t true .K (y₀.x.map y₀.V.inc) (y₀.V.inc ∘ 1) W k.2
    have fr := A.frozen h (fun i w m => (hub i w m).imp_right fun k φ f =>
      ⟨(Int.units_eq_one_or _).resolve_left fun e => k φ f (D.mem_Kω.2 ⟨f.1, e⟩), rfl⟩) t
    filter_upwards [eventually_specialises_polynomials hM am A.arc_twist_anticyclotomic A.near] with y ⟨r, ε, e1, _, S, hS⟩ thru
    have k := hS ι t _ _ _ W (A.atX h) (fun i => thru _ (mem i)) fr.1
    have k0 := hS Q t _ _ _ _ (SliceDominantTwists.atK s (A.arc_twist_anticyclotomic.thru Q) _) (fun q => thru _ q.2) ne
    simp only [Pi.comp_one, map_one, e1, const_one] at k k0 fr fin
    refine ⟨Unit, inferInstance, fun _ => y.V.inc ∘ M.A t true .K y.x 1 W, fun _ => congrArg y.V.inc (hM.A_empty y.near k.1 t (hM.isUnit r t k.1)),
      fun u => ?_, fin y S _ _ k0.2 fun i => ⟨_, k.2 i.2, fr.2 i.2⟩⟩
    have d (i) : deg D.K D.Kω (W i).w = 1 :=
      let z := W i
      (G.PlaceDescent.deg_smul ((BundledLayer.K D.toR).gal.conj_mem _ z.2.2) fun _ => D.conj_mem_Kω (D.K_le_F z.2.2)).trans (G.PlaceDescent.deg_eq_one.2 (s.2 _ (mem i)))
    simp only [d, Nat.cast_one, one_mul, Fintype.prod_unique]
    exact hM.ev_artinω r t { k.1 with branch := fun _ => rfl } o _ u
  obtain ⟨θ, d, one⟩ := exists_dual y₀ (L := B.U) (L' := L.U) st.galois.le (fun g a h b => by
    have : (L.U.toSubgroup.subgroupOf B.U).Normal := ⟨fun x m g => st.galois.conj_mem _ g.2 _ m⟩
    have := isCyclic_of_prime_card e
    exact Subgroup.Normal.quotient_commutative_iff_commutator_le.1 this.isMulCommutative
      (Subgroup.commutator_mem_commutator (g₁ := (⟨g, a⟩ : B.U.toSubgroup)) (g₂ := ⟨h, b⟩) trivial trivial)) (e.trans (pow_one p).symm)
  have h (i) : At false (.of B) y₀.x (θ i) W :=
    ⟨by simp, fun w n _ m => st.galois.le (un w n m), d.isFin (L := .of B) (L' := .of L) un i, th, o.lower⟩
  let I := {i : Fin (p ^ 1) // i ≠ 0}
  obtain ⟨v, A, ne, fin⟩ := ex (I × Finset ι) fun k => M.A t false (.of B) (y₀.x.map y₀.V.inc) (y₀.V.inc ∘ θ k.1) W k.2
  have fr (i : I) := A.frozen (h i) (fun j w m => (hub j w m).imp_right fun k φ f q => i.2 (d.inj _ _ fun g m => by
    let c : B.U.toSubgroup →* y₀.V.O := ⟨⟨(θ i ·.1), d.triv _ _ (one_mem _)⟩, fun a b => d.mul _ _ a.2 _ b.2⟩
    have lt : L.U.toSubgroup.subgroupOf B.U < c.ker := SetLike.lt_iff_le_and_exists.2 ⟨fun g => d.triv i g, ⟨φ, f.1⟩, q, k φ f⟩
    have : (L.U.toSubgroup.subgroupOf B.U).FiniteIndex := ⟨(BundledLayer.step_prime st).ne_zero⟩
    rw [one]
    exact (Subgroup.index_eq_one.1 (((BundledLayer.step_prime st).eq_one_or_self_of_dvd _ (Subgroup.index_dvd_of_le lt.le)).resolve_right
      (Subgroup.index_strictAnti lt).ne)).ge (Subgroup.mem_top ⟨g, m⟩))) t
  filter_upwards [eventually_specialises_polynomials hM am A.arc_twist_anticyclotomic A.near, eventually_unram X L] with y ⟨r, ε, e1, hε, S, hS⟩ un thru
  have k (i : I) := hS ι t _ _ _ W (A.atX (h i)) (fun i => thru _ (mem i)) (fr i).1
  have k0 := hS Q t _ _ _ _ (SliceDominantTwists.atK s (A.arc_twist_anticyclotomic.thru Q) _) (fun q => thru _ q.2) ne
  simp only [Pi.comp_one, e1, const_one] at k0
  have pw (i) (g) (m : g ∈ B.U) : ∃ k : ℕ, A.j (θ i g) ^ p ^ k = 1 := (SliceEulerFactors.fin_pow (h i).fin m).imp fun k e => by rw [← map_pow, e, map_one]
  have d' : Dual B.U L.U fun i => ε ∘ A.j ∘ θ i := ⟨d.1, d.2, d.3,
    fun i g a h b => by simp only [comp_apply, d.mul i g a h b, map_mul, (hε _ _ (pw i g a) (pw i h b)).1],
    fun i g m => by simp only [comp_apply, d.triv i g m, map_one, e1],
    fun i j e => d.inj i j fun g m => A.j_inj ((hε _ _ (pw i g m) (pw j g m)).2 (e g m))⟩
  refine ⟨I, inferInstance, fun i => y.V.inc ∘ M.A t false (.of B) y.x (ε ∘ A.j ∘ θ i) W,
    fun i => congrArg y.V.inc (hM.A_empty y.near (k i).1 t (hM.isUnit r t (k i).1)), fun u => ?_, fin y S _ _ k0.2 fun i => ⟨_, (k i.1).2 i.2, (fr i.1).2 i.2⟩⟩
  rw [hM.ev_artin (L := .of B) (L' := .of L) r t d' ⟨by simp, fun w n _ m => st.galois.le (un w n m), KuriharaNumbers.KuriharaLevel.isFin_one, fun i => thru _ (mem i), o.lower⟩ un o,
    Fintype.prod_eq_mul_prod_subtype_ne _ 0]
  simp only [one, one_mul, Pi.comp_one, map_one, e1, const_one]; rfl

theorem Meas.Laws.eventually_step (hM : M.Laws) (am : M.Ample) {B L : BundledLayer D.toR} (st : G.Step D.toR B.U L.U) (s : (⊤ : D.Layer).Splits Q)
    {W : ι → PlaceAboveAuxiliaryPrime D} {W' : κ → PlaceAboveAuxiliaryPrime D} {π : κ → ι} (o : Above B.U L.U W W' π) (mem : ∀ i, (W i).1 ∈ Q) (t : Bool) :
    ∀ᶠ y : Gen X in big X, y.x.Thru Q → ∃ (n : ℕ) (b : Fin n → Finset ι → y.Ω), (∀ s, b s ∅ = 1) ∧
      (∀ u : ι → y.Ω, letI v (i : ι) : y.Ω := deg B.U L.U (W i).w * u i
        G.ev (y.V.inc ∘ M.A t false (.of L) y.x 1 W') (u ∘ π) = G.ev (y.V.inc ∘ M.A t false (.of B) y.x 1 W) v * ∏ s, G.ev (b s) v) ∧
      (∃ V : ValuationSubring y.Ω, (∀ n : ℕ, (n : y.Ω)⁻¹ ∈ V) ∧ (∀ s J, b s J ∈ V) ∧ ∀ J : Finset Q, J.card = 2 → (y.V.inc ∘ M.BaseFieldPolynomials false y.x Q t) J ∉ V) ∧
      ∀ g : Matrix Q Q y.Ω, IsSkew id g → pminor g = y.V.inc ∘ M.BaseFieldPolynomials false y.x Q t →
      ∃ b' : Fin n × Finset ι → y.Ω, ∀ N : Matrix Q Q y.Ω, IsSkew id N →
        Spec (Sum.elim (y.V.inc ∘ M.BaseFieldPolynomials false y.x Q t) b.uncurry) (Sum.elim (pminor N) b') := by
  filter_upwards [SliceInductiveStep.step hM am st s o mem t] with y h th
  obtain ⟨I, _, b, one, ar, c, f⟩ := h th
  obtain ⟨V, v1, v2, v3⟩ := f.val
  let e := (Fintype.equivFin I).symm
  refine ⟨_, fun i => b (e i), fun _ => one _, fun u => by rw [ar, ← e.prod_comp], ⟨V, v1, fun i J => v2 (e i, J), v3⟩,
    fun g sk eq => ⟨fun k => c (e k.1, k.2), fun N hN => ?_⟩⟩
  rw [← eq] at f ⊢
  obtain ⟨S, h⟩ := G.TwistRankBound.Sp.of_spec (f.skew sk hN)
  exact S.spec (Sum.forall.2 ⟨fun J => h (.inl J), fun k => h (.inr (e k.1, k.2))⟩)

end ArtinSoluble.L.SliceTheory
