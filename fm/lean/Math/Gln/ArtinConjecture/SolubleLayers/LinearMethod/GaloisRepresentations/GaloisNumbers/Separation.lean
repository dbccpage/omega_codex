import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisNumbers
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisNumbers.SelmerInduction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisNumbers.SahLemma
noncomputable section
namespace ArtinSoluble.L.Rep.Point
open Matrix Lines Tate Module
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A k ν ι κ : Type} [CommRing A] [CA.IsCNL A] [Field k] [Algebra A k]
  [Fintype ν] [DecidableEq ν] [Fintype ι] [Fintype κ] [DecidableEq κ] {S T Z : Set (Place p)} {Q : ι → Marked p} {q : Marked p}
  {W : MatRep K.toSubgroup ν k} {e : Fin (2 * half K ν) → Chain K k ν} {ℓ : ι → ν → k}
  {H : Subgroup K.toSubgroup} {γ τ : K.toSubgroup} {l l' : ν → k} {J J₀ : Finset (Marked p)}
open D.Cond hiding lev

structure Fit (Z : Set (Place p)) (H : Subgroup K.toSubgroup) (γ : K.toSubgroup) (J : Finset (Marked p)) : Prop where
  each : ∀ q ∈ J, D.IsStd K q ∧ q.w.D ≤ K ∧ q.w ∉ Z ∧ γ⁻¹ * inK K.toSubgroup q.φ ∈ H
  distinct : D.Distinct K J

theorem Fit.left (f : Fit Z H γ (J ∪ J₀)) : Fit Z H γ J :=
  ⟨fun q h => f.each q (Finset.mem_union_left _ h), f.distinct.mono Finset.subset_union_left⟩

variable (h : Adapted A W S H γ τ l) (hl : l ⬝ᵥ l' = 1 ∧ W γ *ᵥ l' = l') (hZ : IsPrimeSet K Z)
include h

include hl in
omit [CA.IsCNL A] in
theorem Fit.lines (f : Fit (S ∪ Z) H γ J) : AreLines W S (fun _ => l) (fun _ => l') J := by
  refine ⟨fun q hq => ?_, f.distinct⟩
  obtain ⟨a, b, c, d⟩ := f.each q hq
  have : W (inK K q.φ) = W γ := by rw [← mul_inv_cancel_left γ (inK _ _), map_mul, (h.triv _ d).1, mul_one]
  exact ⟨a, q.w.I_le_D.trans b, fun x => c (.inl x), this ▸ h.line, hl.1, this ▸ hl.2⟩

include hZ

theorem Fit.exists_prime (f : Fit (S ∪ Z) H γ J) {δ} (hδ : δ ∈ H) : ∃ q ∉ J, Fit (S ∪ Z) H γ (insert q J) ∧
    ∀ (W : MatRep K.toSubgroup ν k), ∀ x ∈ W.cocycles A (D.Cond.lev K S J), x (inK K q.φ) = x (δ * γ) := by
  have hT := (Bundle.level h.level (Subtype.val : J → _)).toIsPrimeSet.union hZ
  obtain ⟨q, hq, hD, ht, hn, hr, he, -⟩ := chebotarev hT (δ * γ).2 Set.countable_empty
  have hd : q.IsDeep K := ⟨hq, (hq.isFrob.isDeep_iff hq.moving.not_mem_pPlaces).2 (by simp [he, (h.triv δ hδ).2, h.eps_γ])⟩
  have hr : (((δ * γ)⁻¹ * inK _ q.φ : K.toSubgroup) : 𝔾 p) ∈ ramKer K (D.Cond.lev K S J ∪ Z) := by simpa only [Subgroup.coe_mul, Subgroup.coe_inv, coe_φ hd] using hr
  have ne : ∀ a ∈ J, q.w.char ≠ a.w.char := fun a ha e => let ⟨g, e⟩ := Place.char_eq_iff.1 e
    hn g (.inl (.inr (e ▸ Bundle.mem_primes _ (Subtype.val : J → _) ⟨a, ha⟩)))
  refine ⟨q, fun a => ne q a rfl, ⟨(Finset.forall_mem_insert _ _ _).2 ⟨⟨⟨hd, ht⟩, hD, fun a => hn 1 (by rw [one_smul]; exact a.imp_left .inl), ?_⟩,
    f.each⟩, (D.Distinct.singleton q).union f.distinct (by simpa using ne)⟩, fun W x hx => ?_⟩
  · have := mul_mem (h.normal.conj_mem δ hδ γ⁻¹)
      (mem_of_mem_ramKer hT.stable h.closed (fun g hg => h.inertia (inertiaOff_anti (fun _ a => .inl (.inl a)) hg)) hr)
    simpa [mul_assoc] using this
  · have := IsContCocycle.mul hx (δ * γ) ((δ * γ)⁻¹ * inK _ q.φ)
    rwa [mul_inv_cancel_left, IsContCocycle.ramKer (MatRep.cocycles_mono Set.subset_union_left hx) hT.stable hr, map_zero, add_zero] at this

theorem exists_walk (he : Indep A W e) (f : Fit (S ∪ Z) H γ J₀) :
    ∃ w : Walk k (K.toSubgroup → ν → k) (Marked p) (Fin (2 * half K ν)) (half K ν), (∀ J, w.ok J → Fit (S ∪ Z) H γ (J ∪ J₀)) ∧
      (∀ x i, w.loc true x i = ev (e i) x) ∧
      ∀ J x, x ∈ w.sel true J J ↔ (x ∈ W.cocycles A (D.Cond.lev K S J) ∧ x τ = 0) ∧ ∀ q ∈ J, l ⬝ᵥ x (inK K q.φ) = 0 := by
  obtain ⟨l', hl⟩ := h.line.exists_fixed
  obtain ⟨e', -, rc⟩ := h.totReg.recip he
  let V b := cond b W (W.tate A)
  have ad : ∀ b, Adapted A (V b) S H γ τ (cond b l l') := Bool.rec (adapted_tate h hl.1 hl.2) h
  choose m hm using fun b => (ad b).line.exists_fixed
  have fd : ∀ b J, FiniteDimensional k ((V b).cocycles A (D.Cond.lev K S J)) := fun b J =>
    Selmer.finite_cocycles h.complex (Bundle.level h.level _) ((ad b).rep.mono Set.subset_union_left)
  have := nonempty h
  refine ⟨{ C b J := (V b).cocycles A (D.Cond.lev K S J) ⊓ LinearMap.ker (LinearMap.proj τ)
            ok J := Fit (S ∪ Z) H γ (J ∪ J₀)
            loc b := .pi fun i => ev (cond b e e' i)
            s b q := dotProductBilin k k (cond b l l') ∘ₗ .proj (inK K.toSubgroup q.τ)
            f b q := dotProductBilin k k (cond b l l') ∘ₗ .proj (inK K.toSubgroup q.φ)
            pos := Nat.mul_pos Fintype.card_pos (Nat.div_pos (Nat.le_of_dvd
              (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) (Selmer.two_dvd_index h.complex)) two_pos)
            card := Fintype.card_fin _
            empty := by rwa [Finset.empty_union]
            dim := fun b J o => ?_, recip := fun {J} o x hx y hy => ?_, lower := fun {b J q x} hq o => ?_
            dense := fun {J} o I _ x hx ind P hP => ?_ }, fun _ => id, fun _ _ => rfl, fun _ _ => Walk.mem_selmer_iff _⟩
  · have L := o.left.lines (ad b) (hm b)
    have r := (ad b).totReg
    have hW := r.tate.rep.mono (T := D.Cond.lev K S J) Set.subset_union_left
    have := Selmer.finite_cocycles h.complex (Bundle.level h.level _) hW
    have h1 := Walk.le_finrank_inf (σ := ν) ((V b).cocycles A (D.Cond.lev K S J)) (.proj τ)
    have h2 := r.tate.finrank_cobd.ge.trans (Submodule.finrank_mono (hW.range_cobd_le (D.Cond.lev K S J)))
    rw [r.finrank_cocycles L.new fun q => (L.line q q.2).line, Fintype.card_coe] at h1
    linarith
  · have L := o.left.lines h hl
    have := rc J _ L.new x hx.1 y hy.1
    rw [Finset.sum_congr rfl fun (q : J) _ => (L.line q q.2).pair_eq h.rep h.level.pPlaces_subset hx.1 hy.1] at this
    rw [← J.sum_coe_sort]; exact this
  · have L := o.left.lines (ad b) (hm b)
    have le := J.subset_insert q
    refine ⟨fun hx => ⟨⟨MatRep.cocycles_mono (lev_mono le) hx.1, hx.2⟩, ?_⟩, fun ⟨hx, h0⟩ => ⟨Lines.lower hx.1
      (fun g hg x => by simp [(ad b).rep.unr g (inertiaOff_anti Set.subset_union_left hg)]) fun w hw hn => ?_, hx.2⟩⟩
    · simp [IsContCocycle.unr hx.1 _ (L.τ_mem le (J.mem_insert_self q) hq)]
    obtain ⟨⟨a, ha⟩, hw⟩ := Set.mem_iUnion.1 (hw.resolve_left fun h => hn (.inl h))
    obtain rfl : a = q := (Finset.mem_insert.1 ha).resolve_right fun h => hn (.inr (Set.mem_iUnion.2 ⟨⟨a, h⟩, hw⟩))
    have l := L.line a ha
    refine ⟨a, l.std.1, fun H => ?_, hw, (l.τ_eq (ad b).rep hx.1).trans (smul_eq_zero_of_left h0 _)⟩
    obtain ⟨g, hg, rfl⟩ := hw
    exact hn ((Bundle.level h.level _).stable g hg _ H)
  · obtain ⟨δ, hδ, n⟩ := Density.exists_eval_line_ne_zero (fun b => sah_adaptedPoint (ad b)) (distinct h).1 (distinct h).2 x
      (fun b i => IsContCocycle.mul (hx b i).1) (fun b c ⟨v, hv⟩ => by
        obtain ⟨-, a, ha, o⟩ := (ad b).scalar
        have h0 : ∀ i, x b i τ = 0 := fun i => (hx b i).2
        obtain rfl : v = 0 := (smul_eq_zero_iff_right (sub_ne_zero.2 fun e : a = 1 => o (e ▸ .one))).1 <| by
          rw [sub_smul]; simpa [h0, ha, smul_mulVec] using (hv τ).symm
        exact funext (Fintype.linearIndependent_iff.1 (ind b) c (funext fun g => by simpa using hv g)))
      (fun b => dotProductBilin k k (cond b l l')) (fun b a => one_ne_zero ((hm b).1.symm.trans (LinearMap.congr_fun a _))) γ hP
    obtain ⟨q, hq, o', E⟩ := o.exists_prime h hZ hδ
    refine ⟨q, fun a => hq (Finset.mem_union_left _ a), by rwa [Finset.insert_union], ?_⟩
    simpa only [LinearMap.comp_apply, LinearMap.proj_apply,
      fun b i => E _ _ (MatRep.cocycles_mono (lev_mono Finset.subset_union_left) (hx b i).1)] using n

omit h hZ in
theorem det_single {r n : ℕ} (I I' : Fin r ↪o Fin n) (ne : I ≠ I') : (of fun j i => (Pi.single (I' j) 1 : Fin n → k) (I i)).det = 0 := by
  by_cases H : ∀ i, I i ∈ Finset.univ.map I'.toEmbedding
  · have c : (Finset.univ.map I'.toEmbedding).card = r := by simp
    exact (ne ((Finset.orderEmbOfFin_unique' c H).trans (Finset.orderEmbOfFin_unique' c (by simp)).symm)).elim
  obtain ⟨i, hi⟩ := not_forall.1 H
  exact det_eq_zero_of_column_eq_zero i fun j => Pi.single_eq_of_ne (fun e => hi (by simp [e])) _

theorem exists_num_ne_zero (he : Indep A W e) (f : Fit (S ∪ Z) H γ J₀) {a : (Fin (half K ν) ↪o Fin (2 * half K ν)) → k} (ha : a ≠ 0) :
    ∃ J, Fit (S ∪ Z) H γ (J ∪ J₀) ∧ ∀ M : LModel A W S (Subtype.val : J → _),
      ∑ I, a I * M.num Subtype.val (fun _ => l) (e ∘ I) .univ ≠ 0 := by
  obtain ⟨w, w1, w2, w3⟩ := exists_walk h hZ he f
  obtain ⟨J, g, x, hx, n⟩ : ∃ J, w.Good J ∧ ∃ x : Fin (half K ν) → _, (∀ j, x j ∈ w.sel true J J) ∧
      ∑ I, a I * (of fun i j => ev (e (I i)) (x j)).det ≠ 0 := by
    by_contra! H
    obtain ⟨P, hP⟩ : ∃ P : MultilinearMap k (fun _ : Fin (half K ν) => Fin (2 * half K ν) → k) k,
        ∀ y, P y = ∑ I, a I * (of fun j i => y j (I i)).det :=
      ⟨∑ I, a I • detRowAlternating.toMultilinearMap.compLinearMap fun _ => LinearMap.funLeft k k I, fun y => by
        rw [MultilinearMap.sum_apply]; rfl⟩
    refine ha (funext fun I => ?_)
    have := w.vanish P (fun J g y hy => by
      choose x hx e using hy
      simp only [hP, ← e, w2, ← H J g x hx]
      exact Finset.sum_congr rfl fun I _ => congrArg _ (det_transpose _).symm) fun j => Pi.single (I j) 1
    rwa [hP, Fintype.sum_eq_single I fun I' ne => by rw [det_single _ _ ne, mul_zero],
      show (of fun j i => (Pi.single (I j) 1 : _ → k) (I i)) = 1 by ext; simp [Pi.single_apply, one_apply, eq_comm], det_one, mul_one] at this
  refine ⟨J, w1 J g.ok, fun M => ?_⟩
  obtain ⟨l', hl⟩ := h.line.exists_fixed
  have L := (w1 J g.ok).left.lines h hl
  have d := h.totReg.isDet M
  have cl := fun I : Fin (half K ν) ↪o _ => rows_closed (c := e ∘ I) h.rep L.new (fun q => (L.line q q.2).line)
    (fun i => mem_cycles_of_indep he _) .univ
  obtain ⟨I₀, -, n₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
  replace n₀ := right_ne_zero_of_mul n₀
  have inj : Function.Injective (LinearMap.pi fun i => ev (e (I₀ i)) ∘ₗ (w.sel true J J).subtype) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [g.perp.1])).2 fun y => by
      obtain ⟨c, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 n₀.isUnit) y
      exact ⟨∑ j, c j • ⟨x j, hx j⟩, funext fun i => by simp [mulVec, dotProduct, mul_comm]⟩
  have m₀ := (d.ne_zero_iff _ (cl I₀)).2 fun y hy H => by
    obtain ⟨v, hv⟩ : ∃ v, cobd W.lin v τ = y τ := by
      obtain ⟨-, a, ha, o⟩ := h.scalar
      refine ⟨(a - 1)⁻¹ • y τ, Eq.trans ?_ (smul_inv_smul₀ (sub_ne_zero.2 fun e : a = 1 => o (e ▸ .one)) _)⟩
      rw [cobd_apply, MatRep.lin_apply, ha, smul_mulVec, one_mulVec, sub_smul, one_smul]
    have H := fun i => ((ev _).map_sub y (cobd W.lin v)).trans (sub_eq_zero.2 ((H i).trans (mem_closed.1 (cl I₀ i) v).symm))
    have := (injective_iff_map_eq_zero _).1 inj ⟨y - cobd W.lin v, (w3 _ _).2 ⟨⟨sub_mem hy ((h.rep.mono Set.subset_union_left).cobd v),
      sub_eq_zero.2 hv.symm⟩, fun q hq => by simpa only [rows, Sum.elim_inr, Finset.mem_univ, if_true, ev_single] using H (.inr ⟨q, hq⟩)⟩⟩
      (funext fun i => H (.inl i))
    exact ⟨v, (sub_eq_zero.1 (congrArg Subtype.val this)).symm⟩
  choose y hy ey using fun q : J => d.surj _ m₀ (Pi.single (.inr q) 1)
  have blk : ∀ I : Fin (half K ν) ↪o _, (of fun i j => ev (rows (Subtype.val : J → _) (fun _ => l) (e ∘ I) .univ i) (Sum.elim x y j)).det =
      (of fun i j => ev (e (I i)) (x j)).det := fun I => by
    refine Eq.trans (congrArg det ?_) ((det_fromBlocks_zero₂₁ (of fun i j => ev (e (I i)) (x j)) (of fun i j => ev (e (I i)) (y j)) 1).trans (by simp))
    ext (i | i) (j | j)
    exacts [rfl, rfl, by simpa [rows] using ((w3 _ _).1 (hx j)).2 i i.2, (ey j (.inr i)).trans (by simp [Pi.single_apply, one_apply])]
  have cr := fun I => d.cross (Sum.elim x y) (Sum.rec (fun j => ((w3 _ _).1 (hx j)).1.1) hy) _ _ (cl I₀) (cl I)
  simp only [blk] at cr
  refine left_ne_zero_of_mul (b := (of fun i j => ev (e (I₀ i)) (x j)).det) (Eq.trans_ne ?_ (mul_ne_zero m₀ n))
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun I _ => by rw [num_eq]; linear_combination -a I * cr I

end ArtinSoluble.L.Rep.Point
