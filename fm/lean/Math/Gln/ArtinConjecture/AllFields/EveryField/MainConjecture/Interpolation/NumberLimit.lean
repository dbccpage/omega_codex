import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Interpolation.NumberAlgebra
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Interpolation.NumberLocal
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Interpolation.Representations
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Dictionary
set_option maxHeartbeats 600000
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.Interpolation₂
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open Matrix
open Gal (Mat toMat tri)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O : Type} [CommRing O] [IsCNL O] [IsDomain O] [IsDiscreteValuationRing O]
variable {z : Rep p n O} {Q : ℕ → F.Lev} {Z : ℕ → Rep p n O} {P : ℕ → QPlace} {s : ℕ → GQ} (𝔫 : Sh.Num F)

variable (F) in
def DecompositionGroupRat (P : QPlace) : Subgroup GQ := P.D ⊓ F.G.comap (ofAbsGaloisRat p)

theorem const_mem {P g} (h : g ∈ DecompositionGroupRat F P) : ofAbsGaloisRat p g ∈ (Place.ofQ p P).D ⊓ F.G := ⟨ArtinSoluble.Z.ofSeq_mem_D (s := fun _ => g) (.of_forall fun _ => h.1), h.2⟩
theorem seq_mem (hK : IsFixedField F.G) (h : ∀ m, s m ∈ DecompositionGroupRat F (P m)) : ofSeq p s ∈ (Place.ofSeq p P).D ⊓ F.G :=
  ⟨ArtinSoluble.Z.ofSeq_mem_D (.of_forall fun m => (h m).1), (DeterminantLimit.ofSeq_mem hK).2 (.of_forall fun m => (h m).2)⟩

theorem std_mem (hK : IsFixedField F.G) {P g} (h : g ∈ (Place.ofQ p P).D ⊓ F.G) : toAbsoluteGalois p g ∈ DecompositionGroupRat F P := by
  refine ⟨?_, (FixedSeq.ofAbsGaloisRat_mem hK).2 h.2⟩
  rw [Place.ofQ, Place.D_ofSeq] at h
  refine closure_minimal ?_ (P.isClosed_D.preimage (map_continuous (toAbsoluteGalois p))) h.1
  rintro _ ⟨s, m, rfl⟩
  rw [Set.mem_preimage, toAbsGaloisRat_ofSeq]; exact P.isClosed_D.mem_of_tendsto (tendsto_ultralimit s) m

theorem weil_mem {P g} {a : (ArtinAllFields.Cx.Af 𝔫.K)ˣ} (h : Sh.IsWeil P g a) : g ∈ DecompositionGroupRat F P := by
  obtain ⟨m, e⟩ := (Sh.FixedFieldPlaces.ae 𝔫).exists
  have k := (Sh.FixedFieldPlaces.sym_up e h).mem
  refine ⟨k.1, show ofAbsGaloisRat p g ∈ F.K from ?_⟩
  rw [𝔫.eq]; change toAbsoluteGalois p _ ∈ 𝔫.fld.fixingSubgroup; rw [toAbsGaloisRat_ofAbsGaloisRat, ← e]; exact k.2

theorem lim_weils {J : Type} [Fintype J] (T : F.Lev) {P : J → ℕ → QPlace} {g : J → ℕ → GQ} {a : ℕ → (ArtinAllFields.Cx.Af 𝔫.K)ˣ}
    (w : ∀ j m, Sh.IsWeil (P j m) (g j m) (ArtinAllFields.Cx.part {Sh.FieldType₂.under 𝔫.fld (P j m)} (a m)))
    (h : ∀ᶠ m in NatHyperfilter, Function.Injective (fun j => Sh.FieldType₂.under 𝔫.fld (P j m)) ∧ 𝔫.lev T m = .range fun j => Sh.FieldType₂.under 𝔫.fld (P j m)) :
    𝔫.lim T a = ∏ j, T.loc (.ofSeq p (P j)) (ofSeq p (g j)) := by
  simp only [← fun j => 𝔫.lim_weil T _ _ _ (w j)]
  rw [← _root_.map_prod]
  refine Sh.FixedFieldPlaces.lim_congr 𝔫 T (h.mono fun m ⟨i, e⟩ => ?_)
  have := Sh.FixedFieldPlaces.prod_part (a m) (Set.finite_range fun j => Sh.FieldType₂.under 𝔫.fld (P j m))
  rw [Set.Finite.toFinset_range, Finset.prod_image i.injOn] at this
  rw [Finset.prod_apply, this, e, ArtinAllFields.Cx.part_part, Set.inter_self]

variable (S z Q Z) in
structure Lims : Prop where
  st : Stages S Q
  reps : ∀ᶠ m in NatHyperfilter, IsRep E F.G (Q m).set (Z m)
  ord : ∃ k ≠ 0, ∀ᶠ m in NatHyperfilter, ∀ w ∉ pPlaces p, ∀ g ∈ w.I ⊓ F.G, (Z m).x (g ^ (k : ℕ)) = 1
  x : ∀ s, ofSeq p s ∈ F.G → MCv (fun m => tm (Z m) (ofAbsGaloisRat p (s m))) (tm z (ofSeq p s))
  j : ∀ P, Place.ofQ p P ∈ pPlaces p → MCv (fun m => toMat (Z m).t ((Z m).j (.ofQ p P))) (toMat z.t (z.j (.ofQ p P)))

theorem lims {A : Type} [CommRing A] [IsCNL A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra ℤ_[p] A] {z : Rep p n A} {Z} (h : IsApprox S z Q Z) (f : A →+* O)
    [IsLocalHom f] : Lims S (z.map f) Q fun m => (Z m).map f := by
  have k {M : ℕ → Mat n A} {N : Mat n A} (c : ∀ e : ℕ, ∀ᶠ m in NatHyperfilter, ∀ i k, M m i k - N i k ∈ maximalIdeal A ^ e) :
      MCv (fun m => toMat (f ∘ (Z m).t) ((M m).map f)) (toMat (f ∘ z.t) (N.map f)) := by
    simp only [h.t]
    exact Matrix.ext fun i k => converges_mul₂ (a := fun _ => Gal.wt (f ∘ z.t) i k) (a' := fun m => f (M m i k)) (b' := f (N i k)) rfl
      (congrArg (UltraRing.map f) (cv_iff_eventually_sub_mem_pow.2 fun e => (c e).mono fun _ h => h i k))
  obtain ⟨e, a⟩ := h.alg
  exact ⟨h.stages, h.tuple.mono fun _ t => t.1.map f, ⟨p ^ e, NeZero.ne _, a.mono fun _ a w n g m => by simp [(a w g m).1 n]⟩, fun s m => k (h.x s m), fun P m => k (h.j _ m ⟨P, rfl⟩)⟩

variable [PComplete p O] [CharZero O]

theorem cv_padicIntHom_eps_ofSeq (s : ℕ → GQ) : Cv (fun m => padicIntHom p O (ArtinSoluble.eps p (ofAbsGaloisRat p (s m)))) (padicIntHom p O (ArtinSoluble.eps p (ofSeq p s))) := cv_iff_eventually_sub_mem_pow.2 fun e => by
  obtain ⟨c, ct, h⟩ : ∃ c : GQ → ℤ_[p]ˣ, Continuous c ∧ ∀ g, ArtinSoluble.eps p g = c (toAbsoluteGalois p g) := ⟨_, cyclotomicCharacter.continuous p ℚ Qb, fun _ => rfl⟩
  simp only [h, toAbsGaloisRat_ofAbsGaloisRat, toAbsGaloisRat_ofSeq]
  filter_upwards [(((Units.continuous_val.comp ct).tendsto _).comp (tendsto_ultralimit s)).eventually_mem
    (Metric.closedBall_mem_nhds _ (zpow_pos (Nat.cast_pos.2 (NeZero.pos p)) (-e : ℤ)))] with m k
  rw [mem_closedBall_iff_norm, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton] at k
  exact Ideal.mem_of_dvd _ (by simpa using map_dvd (padicIntHom p O) k) (Ideal.pow_mem_pow (PComplete.mem_maximalIdeal p O) e)

variable (rep : IsRep E F.G S.set z)
include rep

theorem isLoc_tame {w : Place p} (t : w ∉ pPlaces p) {g₀} (c : ∀ g ∈ w.D ⊓ F.G, Commute (tm z g) (tm z g₀)) {α : Fin (n + 1) → O} (inj : Function.Injective α)
    (r : (tm z g₀).charpoly = ∏ i, (.X - .C (α i))) :
    ∃ χ, Interpolation₂.IsLoc F z w χ ∧ χ g₀ = α ∧ ∀ g (q : Polynomial O) i, tm z g = Polynomial.aeval (tm z g₀) q → χ g i = q.eval (α i) := by
  obtain ⟨χ, a, b, e⟩ := exists_diag inj r
  exact ⟨fun g => χ (tm z g), ⟨fun g m g' m' => by rw [pointMatrix_mul rep m.2 m'.2, b _ _ (c g m) (c g' m')], fun g m => a _ (c g m), (absurd · t)⟩,
    funext (by simpa using e .X), fun g q i h => by simp only [h, e]⟩

theorem deep_comm {w : Place p} (dp : w.IsDeep F.G) {g g'} (m : g ∈ w.D ⊓ F.G) (m' : g' ∈ w.D ⊓ F.G) : Commute (tm z g) (tm z g') :=
  (pointMatrix_mul rep m.2 m'.2).symm.trans ((congrArg _ (dp.commute (K := F.K) m m').eq).trans (pointMatrix_mul rep m'.2 m.2))

theorem pointMatrix_pow {g} (m : g ∈ F.G) (k : ℕ) : tm z (g ^ k) = tm z g ^ k := by
  induction k with | zero => simpa using pointMatrix_one rep | succ k ih => rw [pow_succ, pointMatrix_mul rep (pow_mem m k) m, ih, pow_succ]

variable (hK : IsFixedField F.G) (h : Lims S z Q Z) {δ : Fin (n + 1) → S.H →* Oˣ} (nb : MC.Numbers δ z)

variable (Z δ P) in
structure Along (χ : ℕ → 𝔾 p → Fin (n + 1) → O) : Prop where
  loc : ∀ᶠ m in NatHyperfilter, Interpolation₂.IsLoc F (Z m) (.ofQ p (P m)) (χ m)
  irr : ∀ᶠ m in NatHyperfilter, Place.ofQ p (P m) ∉ pPlaces p → ∃ g ∈ (Place.ofQ p (P m)).D ⊓ F.G, ∀ i k, i ≠ k → χ m g i ≠ padicIntHom p O (ArtinSoluble.eps p g) * χ m g k
  cv : ∀ s : ℕ → GQ, (∀ m, s m ∈ DecompositionGroupRat F (P m)) → ∀ i, Cv (fun m => χ m (ofAbsGaloisRat p (s m)) i) (δ i (S.loc (.ofSeq p P) (ofSeq p s)))

include hK h nb

theorem along_wild {P} (hw : Place.ofQ p P ∈ pPlaces p) : ∃ χ, Along Z (fun _ => P) δ χ := by
  refine ⟨_, h.reps.mono fun m r => isLoc_wild r hw, .of_forall fun _ => absurd hw, fun s hs i => ?_⟩
  have m : _ ∈ (Place.ofQ p P).D ⊓ F.G := seq_mem hK hs
  obtain ⟨b, -, e, d⟩ := flag rep hw m.2
  obtain ⟨B, hB⟩ := (h.reps.mono fun m r => flag r hw (const_mem (hs m)).2).choice
  rw [Place.mem_D.1 m.1] at e
  have : MCv B b := ((toMat_unit (rep.j_mem _ hw) z.t).map (algebraMap O (UltraRing O)).mapMatrix).mul_left_cancel (by
    rw [← RingHom.map_mul, ← e, RingHom.map_mul, ← h.j P hw, ← h.x s m.2, ← RingHom.map_mul, ← RingHom.map_mul]
    exact mlim_congr_of_eventually_eq (hB.mono fun m k => by have := k.2.1.symm; rwa [Place.mem_D.1 (const_mem (hs m)).1] at this))
  exact (mk_ae (hB.mono fun m k => congrFun (k.2.2 (const_mem (hs m)).1).symm i)).trans
    ((congrFun₂ this i i).trans (congrArg (algebraMap O _) ((congrFun (d m.1) i).trans (nb.wild _ hw _ m i).symm)))

theorem along_tame (mem : Place.ofSeq p P ∈ S) (dp : (Place.ofSeq p P).IsDeep F.G) (hs : ∀ m, s m ∈ DecompositionGroupRat F (P m))
    (inj : Function.Injective fun i => (δ i (S.loc (.ofSeq p P) (ofSeq p s))).1) : ∃ χ, Along Z P δ χ := by
  let := (padicIntHom p O).toAlgebra
  have ms := seq_mem hK hs
  have tame : ∀ᶠ m in NatHyperfilter, Place.ofQ p (P m) ∉ pPlaces p := Ultrafilter.eventually_not.2 fun k =>
    dp.1.not_mem_pPlaces (DeterminantLimit.char_ofSeq.2 (k.mono fun _ k => Germ.const_inj.1 ((DeterminantLimit.char_ofQ _).symm.trans k)))
  obtain ⟨k, k0, ord⟩ := h.ord
  have cm : ∀ᶠ m in NatHyperfilter, ∀ g : DecompositionGroupRat F (P m), Commute (tm (Z m) (ofAbsGaloisRat p g)) (tm (Z m) (ofAbsGaloisRat p (s m))) := DeterminantLimit.los fun g => by
    let t (m) := (g m).1
    have hc (m) : (t * s * t⁻¹ * s⁻¹) m ∈ DecompositionGroupRat F (P m) := by
      simp only [Pi.mul_apply, Pi.inv_apply]; exact mul_mem (mul_mem (mul_mem (g m).2 (hs m)) (inv_mem (g m).2)) (inv_mem (hs m))
    have c := h.x _ (seq_mem hK hc).2
    rw [show ofSeq p (t * s * t⁻¹ * s⁻¹) = 1 by simp [(dp.commute (K := F.K) (seq_mem (s := t) hK fun m => (g m).2) ms).eq], pointMatrix_one rep] at c
    filter_upwards [eventually_eq_one_of_pow_eq_one (c.trans (RingHom.map_one _)) k0, ord, h.reps, tame] with m c ord r tame
    have a := const_mem (g m).2; have b := const_mem (hs m); have d := (const_mem (hc m)).2
    simp only [Pi.mul_apply, Pi.inv_apply, _root_.map_mul, _root_.map_inv, t] at c d
    have e := pointMatrix_mul r d (mul_mem b a).2
    rw [c (by rw [← pointMatrix_pow r d, tm, ord _ tame _ ⟨Place.commutator_mem_I a.1 b.1, d⟩, Gal.toMat_one]), one_mul] at e
    rw [commute_iff_eq, ← pointMatrix_mul r a.2 b.2, ← pointMatrix_mul r b.2 a.2, ← e]; group
  obtain ⟨a, ca, ha⟩ := exists_converging_charpoly_roots (h.x s ms.2) inj (nb.roots _ mem _ ms)
  obtain ⟨χ, hχ⟩ := Eventually.choice (show ∀ᶠ m in NatHyperfilter, ∃ χ, Interpolation₂.IsLoc F (Z m) (.ofQ p (P m)) χ ∧ χ (ofAbsGaloisRat p (s m)) = (a · m) by
    filter_upwards [cm, ha, h.reps, tame, (h.st.set P).1 mem] with m cm ha r t mem
    refine (isLoc_tame r t (fun g hg => ?_) ha.1 ha.2).imp fun _ k => ⟨k.1, k.2.1⟩
    have := DeterminantLimit.rep_std hK (r.small ⟨_, mem, t⟩).isRep (DeterminantLimit.stage_fixed h.st m) ⟨g, hg.2⟩
    rw [r.rep_apply, r.rep_apply] at this
    rw [tm, ← this]; exact cm ⟨_, std_mem hK hg⟩)
  replace ca (i) : Cv (fun m => χ m (ofAbsGaloisRat p (s m)) i) _ := (mk_ae (hχ.mono fun _ k => congrFun k.2 i)).trans (ca i)
  refine ⟨χ, hχ.mono fun _ k => k.1, ?_, fun t ht => ?_⟩
  · refine .mono ?_ fun m k _ => ⟨_, const_mem (hs m), k⟩
    simp only [eventually_all]
    exact fun i k ne => eventually_ne_of_converges (ca i) (converges_mul₂ (cv_padicIntHom_eps_ofSeq (p := p) s) (ca k)) (by simpa [show ArtinSoluble.eps p (ofSeq p s) = 1 from dp.2 ms] using inj.ne ne)
  let d (t : ℕ → GQ) (i) := algebraMap O (UltraRing O) (δ i (S.loc (.ofSeq p P) (ofSeq p t)))
  have k (j : ℕ) : ∑ i, (UltraRing.mk (fun m => χ m (ofAbsGaloisRat p (t m)) i) - d t i) * d s i ^ j = 0 := by
    induction j generalizing t with
    | zero =>
      simp only [pow_zero, mul_one, Finset.sum_sub_distrib, d, ← map_sum, Finset.sum_fn]
      rw [sub_eq_zero, ← trace_eq (nb.roots _ mem _ (seq_mem hK ht))]
      exact (mk_ae (hχ.mono fun m k => (trace_eq (k.1.roots _ (const_mem (ht m)))).symm)).trans (converges_trace_of_matrixConverges (h.x t (seq_mem hK ht).2))
    | succ j ih =>
      refine (Finset.sum_congr rfl fun i _ => ?_).trans (ih (t * s) fun m => mul_mem (ht m) (hs m))
      have := (mk_ae (hχ.mono fun m k => congrFun (k.1.mul _ (const_mem (ht m)) _ (const_mem (hs m))) i)).trans
        (UltraRing.mk.map_mul (fun m => χ m (ofAbsGaloisRat p (t m)) i) fun m => χ m (ofAbsGaloisRat p (s m)) i)
      rw [ca i] at this
      simp only [d, Pi.mul_apply, _root_.map_mul, this, S.loc_mul (seq_mem hK ht) ms, Units.val_mul]; ring
  exact fun i => sub_eq_zero.1 (congrFun (eq_zero_of_forall_pow_sum_mul_pow_eq_zero (f := d s) ((FaithfulSMul.algebraMap_injective O _).comp inj) fun j => k j) i)

theorem exists_stage_numbers (dp : S.IsDeep) (inj : ∀ v : Sh.Tame S, Function.Injective fun i => (δ i v.φ).1) : ∃ δ' : ∀ m, Fin (n + 1) → (Q m).H →* Oˣ,
    (∀ᶠ m in NatHyperfilter, MC.Numbers (δ' m) (Z m) ∧ (∀ i a, (δ' m i a).1 - 1 ∈ maximalIdeal O) ∧ ∀ w ∈ tames (Q m), ∀ i k, i ≠ k →
      ∃ g : F.G, ↑g ∈ w.D ∧ (δ' m i ((Q m).loc w g)).1 ≠ padicIntHom p O (F.ε g) * δ' m k ((Q m).loc w g)) ∧
    ∀ i (a : ℕ → _), Cv (fun m => (δ' m i (𝔫.lim (Q m) fun _ => a m)).1) (δ i (𝔫.lim S a)) := by
  have ex (v : S.primes) : ∃ P, F.prime (.ofSeq p P) = v ∧ ∃ χ, Along Z P δ χ := by
    have wi {w} (e : F.prime w = v) : Wild v.1 ↔ w ∈ pPlaces p := by rw [← e, Wild, ← F.mover_smul, Place.smul_mem_pPlaces]
    by_cases w : Wild v.1
    · obtain ⟨P, e⟩ := Th.exists_ofQ 𝔫 (v := v.1) ⟨p, w⟩
      exact ⟨_, e.symm, along_wild rep hK h nb ((wi e.symm).1 w)⟩
    have e := StageFunctoriality.prime_seq (v := v.1)
    have mem : Place.ofSeq p v.1.seq ∈ S := S.prime_mem_primes.1 (by rw [e]; exact v.2)
    choose s hs using fun m => Sh.FieldType₂.exists_weil 𝔫.fld (v.1.seq m) (𝔫.gen v m).ϖ
    refine ⟨_, e, along_tame rep hK h nb mem ((dp _ mem).resolve_left (mt (wi e).2 w)) (fun m => weil_mem 𝔫 (hs m)) ?_⟩
    rw [← 𝔫.lim_weil S _ _ _ hs, Sh.FixedFieldPlaces.lim_congr 𝔫 S (b := fun m => (𝔫.gen v m).ϖ), 𝔫.lim_ϖ S ⟨v, w⟩]
    exacts [inj _, (𝔫.gen_seq v.1.seq).mono fun m k => by rw [← k, e, (𝔫.valid v w m).ϖ_at]]
  choose P e χ al using ex
  have lv : ∀ᶠ m in NatHyperfilter, Function.Injective (fun j => Sh.FieldType₂.under 𝔫.fld (P j m)) ∧ 𝔫.lev S m = .range fun j => Sh.FieldType₂.under 𝔫.fld (P j m) := by
    filter_upwards [eventually_all.2 fun v => 𝔫.gen_seq (P v), 𝔫.injOn S] with m k i
    simp only [← k, e]; exact ⟨i.injective, Set.image_eq_range ..⟩
  have su : ∀ᶠ m in NatHyperfilter, ∀ u ∈ Q m, ∃ j, F.prime u = F.prime (.ofQ p (P j m)) := by
    filter_upwards [lv, Th.lev_stages 𝔫 h.st] with m lv eq u hu
    replace hu := (Q m).prime_mem_primes.2 hu
    obtain ⟨j, k⟩ := (eq.trans lv.2).subset ⟨_, hu, rfl⟩
    exact ⟨j, (𝔫.existsUnique_prime fun _ => 𝔫.pl (F.prime u) 0).unique (.of_forall (Th.pl_eq_pl_zero_of_isFixed 𝔫 (DeterminantLimit.stage_fixed h.st m _ ((Q m).mem_primes.1 hu))))
      (.of_forall fun _ => (𝔫.gen_const ..).trans k)⟩
  obtain ⟨δ', hδ⟩ := Filter.skolem.1 (show ∀ᶠ m in NatHyperfilter, ∃ δ : _ → (Q m).H →* Oˣ, MC.Numbers δ (Z m) ∧
      ∀ j, ∀ g ∈ (Place.ofQ p (P j m)).D ⊓ F.G, ∀ i, δ i ((Q m).loc (.ofQ p (P j m)) g) = χ j m g i by
    filter_upwards [lv, su, h.reps, eventually_all.2 fun v => (al v).loc,
      eventually_all.2 fun v => (h.st.set (P v)).1 (S.prime_mem_primes.1 (by rw [e]; exact v.2))] with m lv su r l mem
    refine exists_of_loc r mem (fun a b (k : F.prime _ = F.prime _) => lv.1 (by simp only [← 𝔫.gen_const _ 0, k])) su l)
  refine ⟨δ', ?_, fun i a => ?_⟩
  · filter_upwards [hδ, su, h.reps, eventually_all.2 fun v => (al v).irr] with m hδ su r irr
    refine ⟨hδ.1, numbers_small r hδ.1, fun u hu i k ne => ?_⟩
    obtain ⟨j, eq⟩ := su u hu.1
    obtain ⟨c, hc, rfl⟩ := F.prime_eq_iff.1 eq
    obtain ⟨g, hg, irr⟩ := irr j (mt Place.smul_mem_pPlaces.2 hu.2)
    refine ⟨⟨c, hc⟩ * ⟨g, hg.2⟩ * (⟨c, hc⟩ : F.G)⁻¹, Place.conj_mem_D_smul.2 hg.1, ?_⟩
    rw [F.ε.map_mul, F.ε.map_mul, F.ε.map_inv, mul_inv_cancel_comm]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, (Q m).loc_smul hc, hδ.2 j g hg]; exact irr i k ne
  choose s hs using fun v m => Sh.FieldType₂.exists_weil 𝔫.fld (P v m) (a m)
  have ms (v m) := weil_mem 𝔫 (hs v m)
  rw [Cv, lim_weils 𝔫 S hs lv, _root_.map_prod, Units.coe_prod, _root_.map_prod, ← Finset.prod_congr rfl fun v _ => (al v).cv _ (ms v) i, ← _root_.map_prod]
  apply mk_ae
  filter_upwards [hδ, lv, Th.lev_stages 𝔫 h.st] with m hδ lv eq
  rw [lim_weils 𝔫 (Q m) (fun v _ => hs v m) (.of_forall fun k => ⟨lv.1, (Th.lev_fixed 𝔫 (DeterminantLimit.stage_fixed h.st m) k).trans (eq.trans lv.2)⟩), _root_.map_prod, Units.coe_prod,
    Finset.prod_apply]
  exact Finset.prod_congr rfl fun v _ => hδ.2 v _ (const_mem (ms v m)) i

end ArtinAllFields.EF.MC.Interpolation₂
