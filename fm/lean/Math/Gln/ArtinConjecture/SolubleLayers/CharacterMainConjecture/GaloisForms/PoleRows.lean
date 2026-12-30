import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.GaloisFittingIdeal
noncomputable section
namespace ArtinSoluble.C.Gal.Pole
open Zeta.Gal
open Z Function Submodule Filter PoitouTate₃
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} {K : LimitField p} {T Z : Set (Place p)} {t : Typ B} {r : ℕ}
  {w : Fin (r + 1) → Place p} (P : t.Pres K T w) {M M' : Type} [AddCommGroup M] [AddCommGroup M'] {f : K.toSubgroup → M}

def IsDec (g : K.toSubgroup) (c : P.α → ℤ_[p]) (x : Fin (r + 1) → K.toSubgroup) : Prop := (∀ i, x i • w i = w i) ∧
  ∀ n (F : K.toSubgroup →ₜ* Multiplicative (ZMod (p ^ n))), UnrOut T F →
    ∑ a, (c a).toZModPow n * (F (P.γ a)).toAdd + ∑ i, (F (x i)).toAdd = (F g).toAdd

theorem exists_dec (g) : ∃ c x, IsDec P g c x := by
  let J := Σ n, {F : K.toSubgroup →ₜ* Multiplicative (ZMod (p ^ n)) // UnrOut T F}
  let D (i) := (w i).D.subgroupOf K.toSubgroup
  have cp (i) : CompactSpace (D i) := isCompact_iff_compactSpace.1 ((w i).isClosed_D.preimage continuous_subtype_val).isCompact
  let Φ (F : J) : (P.α → ℤ_[p]) × Additive (∀ i, D i) →+ ZMod (p ^ F.1) :=
    .mk' (fun d => ∑ a, (d.1 a).toZModPow F.1 * (F.2.1 (P.γ a)).toAdd + ∑ i, (F.2.1 (d.2.toMul i)).toAdd) fun a b => by
      simp [add_mul, Finset.sum_add_distrib]; exact add_add_add_comm ..
  suffices h : (⋂ F, {d | Φ F d = (F.2.1 g).toAdd}).Nonempty from h.elim fun d h =>
    ⟨d.1, fun i => d.2.toMul i, fun i => (d.2.toMul i).2, fun n F u => Set.mem_iInter.1 h ⟨n, F, u⟩⟩
  refine CompactSpace.iInter_nonempty (fun F => isClosed_eq ?_ continuous_const) fun s => ?_
  · have : Continuous (PadicInt.toZModPow (p := p) F.1) := ((IsLocallyConstant.iff_eventually_eq _).2 fun x =>
      mem_of_superset (Metric.closedBall_mem_nhds x (zpow_pos (Nat.cast_pos.2 hp.1.pos) (-F.1))) fun y h => Aux.toZModPow_eq_iff.2 h).continuous
    exact (continuous_finset_sum _ fun a _ => (this.comp ((continuous_apply a).comp continuous_fst)).mul continuous_const).add
      (continuous_finset_sum _ fun i _ => continuous_toAdd.comp (F.2.1.continuous.comp
        (continuous_subtype_val.comp ((continuous_apply (A := fun i => D i) i).comp (continuous_toMul.comp continuous_snd)))))
  let H := (Pi.addMonoidHom fun F : s => Φ F).range
  let f (g) (F : s) := (F.1.2.1 g).toAdd
  have o : IsTorsionKilledByPow p (_ ⧸ H) := ⟨s.sup (·.1), QuotientAddGroup.mk_surjective.forall.2 fun x => congrArg (QuotientAddGroup.mk (s := H))
    (funext fun F => show p ^ _ • x F = 0 by
      rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).2 (pow_dvd_pow p (Finset.le_sup (f := fun F : J => F.1) F.2)), zero_mul])⟩
  have h : IsUnramifiedAdditive T f := ⟨fun a b => funext fun F => map_mul F.1.2.1 a b, fun g ⟨v, hv, hg⟩ => funext fun F => F.1.2.2 v hv g hg⟩
  have := (gen_rel P o (h.map (QuotientAddGroup.mk' H))
    (((IsLocallyConstant.iff_continuous f).2 (continuous_pi fun F => F.1.2.1.continuous)).comp (QuotientAddGroup.mk' H))).1
  simp only [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at this
  refine (this (fun a => ⟨(Pi.single a 1, 0), funext fun F => ?_⟩) (fun i g hg => ⟨(0, .ofMul (Pi.mulSingle i ⟨g, hg⟩)), funext fun F => ?_⟩) g).imp
    fun d e => Set.mem_iInter₂.2 fun F hF => by exact congrFun e (⟨F, hF⟩ : s)
  all_goals change Φ F _ = _
  · simp [Φ, f, Pi.single_apply]
  · simp [Φ, f]; rw [Fintype.sum_eq_single i fun j h => by simp [h]]; simp

theorem exists_dir {c x} (h : ∀ g, IsDec P g ((c : K.toSubgroup → P.α → ℤ_[p]) g) ((x : K.toSubgroup → Fin (r + 1) → K.toSubgroup) g))
    (l : Dir p (Cl K.toSubgroup T)) (b : P.α → ℤ_[p]) (a : Fin (r + 1) → ℤ_[p])
    (rel : ∀ j, ∑ i, P.c j i * b i + ∑ i, (l (toCl _ T (el P j i))).toAdd * a i = 0) (d : ℤ_[p]) :
    ∃ m : Dir p (Cl K.toSubgroup T), (∀ i, (m (toCl _ T (P.γ i))).toAdd = b i - (l (toCl _ T (P.γ i))).toAdd * d) ∧
      ∀ g, (m (toCl _ T g)).toAdd = ∑ i, c g i * b i + ∑ i, (l (toCl _ T (x g i))).toAdd * a i - (l (toCl _ T g)).toAdd * d := by
  let sc (d : ℤ_[p]) : Dir p (Cl K.toSubgroup T) := .comp ⟨(AddMonoidHom.mulRight d).toMultiplicative, continuous_mul_const d⟩ l
  let π (n) : Multiplicative ℤ_[p] →ₜ* Multiplicative (ZMod (p ^ n)) := ⟨(PadicInt.toZModPow n).toAddMonoidHom.toMultiplicative,
    ((IsLocallyConstant.iff_eventually_eq (PadicInt.toZModPow (p := p) n)).2 fun x =>
      mem_of_superset (Metric.closedBall_mem_nhds x (zpow_pos (Nat.cast_pos.2 hp.1.pos) (-n))) fun y h => Aux.toZModPow_eq_iff.2 h).continuous⟩
  choose F u F1 F2 using fun n => (P.rel n (fun i => (b i).toZModPow n) fun i => (((π n).comp (sc (a i))).comp (toCl _ T)).comp
    ⟨Subgroup.inclusion inf_le_right, continuous_subtype_val.subtype_mk _⟩).2 fun j => by
      rw [← (PadicInt.toZModPow n).map_zero, ← rel j, map_add, map_sum, map_sum]; simp only [← map_mul]; rfl
  let f (g) := ∑ i, c g i * b i + ∑ i, (l (toCl _ T (x g i))).toAdd * a i
  have e (n g) : (f g).toZModPow n = (F n g).toAdd := by
    rw [← (h g).2 n _ (u n)]; simp only [f, map_add, map_sum, F1, ← map_mul]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => F2 n i ⟨x g i, (h g).1 i, (x g i).2⟩)
  obtain ⟨m, hm⟩ := Lev.IsHom.exists_dir (S := T) (h := f) ⟨fun a b => PadicInt.ext_of_toZModPow.1 fun n => by simp [e],
    Lev.continuous_of_dvd fun n g => (((IsLocallyConstant.iff_continuous (F n)).2 (F n).continuous).eventually_eq g).mono fun y k => by
      rw [← Aux.toZModPow_eq_zero, map_sub, e, e, k, sub_self],
    fun v hv g hg => PadicInt.ext_of_toZModPow.1 fun n => by rw [e, map_zero]; exact u n v hv g hg⟩
  have k (g) : ((m * sc (-d)) (toCl _ T g)).toAdd = f g - (l (toCl _ T g)).toAdd * d := by
    change (m _).toAdd + (l _).toAdd * -d = _; simp [hm, sub_eq_add_neg]
  exact ⟨_, fun i => (k _).trans (congrArg (· - _) (PadicInt.ext_of_toZModPow.1 fun n => (e n _).trans (F1 n i))), k⟩

variable {A : Type} [CommRing A] [Module A M] (z : ℤ_[p] →+* A)

def rowOf (l : K.toSubgroup → A) (i : Fin (r + 1)) (g : K.toSubgroup) (c : P.α → ℤ_[p]) (x : Fin (r + 1) → K.toSubgroup) : P.α ⊕ Fin r → A :=
  Sum.elim (fun a => z (c a)) fun j => l (x j.succ) - if j.succ = i then l g else 0

variable [IsLocalRing A] [IsNoetherianRing A] (hA : (p : A) ∈ IsLocalRing.maximalIdeal A)
variable {χ : K.toSubgroup →* Aˣ} {I : Ideal A} (hI : ∀ g, (χ g : A) - 1 ∈ I) (hZ : IsStable K.toSubgroup Z) (hw : IsReps K.toSubgroup Z w)
include hA hI hZ hw

theorem symbol_dec [Module.Finite A M] (ne : I ≠ ⊤) {s} (hs : IsSymbol A ((MatRep.ofChar χ).tensor M) (inertiaOff K.toSubgroup T) Z s)
    (i) (κ : K.toSubgroup) {g d x} (dec : IsDec P g d x) : ∃ V : _ → A, V - rowOf P z (fun g => χ g - 1) i g d x ∈ fil P.α r I 1 ∧
      s (κ • w i, g • κ • w i) () = ∑ k, V k • s (pt P k) () := by
  have st (g : K.toSubgroup) (w) (hw : w ∈ Z) : g • w ∈ Z := hZ g g.2 w hw
  have c := hs.cocycle st (hw.mem 0)
  let h (g : K.toSubgroup) := s (w 0, g • w 0) ()
  let π := Fintype.linearCombination A fun k => s (pt P k) ()
  have loc (i) (g : K.toSubgroup) (hg : g • w i = w i) : h g = (χ g - 1 : A) • s (w i, w 0) () := by
    simp [h, hs.cocycle_eq st (hw.mem 0) (hw.mem i), hg, mvec, sub_smul]
  have hom {Y : Type} [AddCommGroup Y] [Module A Y] (q : M →ₗ[A] Y) (k : ∀ v ∈ I • span A (.range h), q v = 0) : IsUnramifiedAdditive T fun g => q (h g) :=
    ⟨fun a b => by simpa [h, c.mul, mvec, sub_smul, sub_eq_zero] using k _ (smul_mem_smul (hI a) (subset_span ⟨b, rfl⟩)),
      fun g hg => by simp [h, c.unr g hg]⟩
  have sg (j) (a : A) (ha : a ∈ I ^ (0 + wt j)) : a • s (pt P j) () ∈ (fil P.α r I 0).map π :=
    ⟨Pi.single j a, le_comap_single_pi (φ := fun _ => A) (fun j => I ^ (0 + wt j)) ha, by simp [π]⟩
  have gen : span A (.range h) ≤ (fil P.α r I 0).map π := by
    refine le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) ((IsLocalRing.le_maximalIdeal ne).trans (IsLocalRing.maximalIdeal_le_jacobson _))
      (span_le.2 (Set.range_subset_iff.2 fun g => mem_of_small (K := K) hA _ _ fun Y _ _ q o lc k => ?_))
    refine (gen_rel P o (hom q fun v h => k v (mem_sup_right h)) (lc ((c.cont.apply ()).map q))).1
      (fun a => k _ (mem_sup_left (one_smul A (h _) ▸ sg (.inl a) 1 (by simp)))) (fun i g hg => k _ (mem_sup_left ?_)) g
    rw [loc i g hg]
    exact i.cases (by simp [hs.self]) fun i => sg (.inr i) _ (by simpa using hI g)
  suffices m : s (κ • w i, g • κ • w i) () - π (rowOf P z (fun g => χ g - 1) i g d x) ∈ (fil P.α r I 1).map π by
    obtain ⟨e, he, m⟩ := m
    exact ⟨e + rowOf P z (fun g => χ g - 1) i g d x, by simpa using he, ((π.map_add _ _).trans (eq_sub_iff_add_eq.1 m)).symm⟩
  refine mem_of_small (K := K) hA _ _ fun Y _ _ q o lc k => ?_
  have kill (v) (hv : v ∈ I • span A (.range h)) : q v = 0 := k v (smul_le.2 (fun a ha m hm => by
    obtain ⟨x, hx, rfl⟩ := gen hm
    exact ⟨a • x, fun j _ => by simpa [pow_add] using Ideal.mul_mem_mul ha (hx j trivial), π.map_smul _ _⟩) hv)
  have e1 : ∑ a, pmul (d a) (q (h (P.γ a))) + ∑ i, q (h (x i)) = q (h g) := by
    have c := lc ((c.cont.apply ()).map q)
    obtain ⟨ι, _, n, e, j, k, m⟩ := exists_injective_pi_zmod o c.range_finite
    obtain ⟨F, hF, -, u⟩ := (hom q kill).lift c j fun g => k _ ⟨g, rfl⟩
    simp only [hF, m, ← map_sum e, ← map_add e]
    exact congrArg e (funext fun i => by simpa using dec.2 _ _ (u i))
  have mv (v) (hv : v ∈ Z) (g : K.toSubgroup) : s (g • v, w 0) () = (χ g : A) • s (v, w 0) () - h g := by
    have := congrFun (hs.add _ (st g v hv) _ (hw.mem 0) _ (st g _ (hw.mem 0))) ()
    rw [hs.equiv] at this
    simpa [mvec, eq_sub_iff_add_eq] using this
  have m := st κ _ (hw.mem i)
  have e2 := congrArg (fun y => q (y ())) (hs.add _ m _ (st g _ m) _ (hw.mem 0))
  have e3 := kill _ (smul_mem_smul (hI g) (subset_span ⟨κ, rfl⟩))
  have e5 : q (((χ g - 1) * (χ κ - 1) : A) • s (w i, w 0) ()) = 0 :=
    i.cases (by simp [hs.self]) fun i => k _ ⟨Pi.single (.inr i) ((χ g - 1) * (χ κ - 1)), le_comap_single_pi (φ := fun _ => A) (fun j => I ^ (1 + wt j))
      (by simpa [sq] using Ideal.mul_mem_mul (hI g) (hI κ)), by simp [π, pt]⟩
  have e4 : π (rowOf P z (fun g => χ g - 1) i g d x) = ∑ a, z (d a) • h (P.γ a) + ∑ i, h (x i) - (χ g - 1 : A) • s (w i, w 0) () := by
    simp only [fun i => loc i _ (dec.1 i)]
    refine i.cases ?_ fun i => ?_
    all_goals simp [π, Fintype.linearCombination_apply, rowOf, pt, Fin.sum_univ_succ, hs.self, sub_smul, h, add_sub_assoc]
  simp only [Pi.add_apply, mv _ m, mv _ (hw.mem i), e4, pmul_smul z o, map_add, map_sub, map_smul, map_sum] at e1 e2 e3 e5 ⊢
  linear_combination (norm := module) e2 - e1 + e3 - e5

theorem generators (hρ : (MatRep.ofChar χ).IsRep A T) (ne : I ≠ ⊤) {m n : Type} [Fintype n] [DecidableEq n] {D : Matrix m n A} {u}
    (pr : Presents ((MatRep.ofChar χ).H1 A T Z) D u) : letI y := fun j => mvec (u (pt P j)) (RowCoker.gen D) ()
    span A (.range y) = ⊤ ∧ ∀ v : _ → A, ∑ j, v j • y j = 0 → v ∈ span A (.range (row P z χ)) ⊔ fil P.α r I 1 := by
  let y (j) := mvec (u (pt P j)) (RowCoker.gen D) ()
  have sol {Y : Type} [AddCommGroup Y] [Module A Y] (q : RowCoker D →ₗ[A] Y) := (RowCoker.bijOn _ D).mapsTo (Set.mem_univ q)
  have top : span A (.range y) = ⊤ := by
    have := (symbol_rel P z hA hI hZ hw ne ((pr _).mapsTo (sol (span A (.range y)).mkQ))).1 fun j =>
      (map_matVec _ _ _ _).symm.trans ((Quotient.mk_eq_zero _).2 (subset_span ⟨j, rfl⟩))
    rw [← ker_mkQ (span A (.range y)), LinearMap.ker_eq_top]
    exact (RowCoker.bijOn _ D).injOn trivial trivial ((pr _).injOn (sol _) (sol 0) (this.trans (by ext; simp [mvec])))
  refine ⟨top, fun v (hv : ∑ j, v j • y j = 0) => ?_⟩
  refine mem_of_small (K := K) hA _ _ fun Y _ _ q o lc k => ?_
  obtain ⟨s, hs, c⟩ := exists_symbol P z hA hI hZ hw hρ q o lc (fun j => k _ (mem_sup_left (subset_span ⟨j, rfl⟩))) fun x h => k x (mem_sup_right h)
  obtain ⟨φ, -, rfl⟩ := ((pr Y).comp (RowCoker.bijOn _ D)).surjOn hs
  have c' (j) : φ (y j) = q (Pi.single j 1) := (map_matVec _ _ _ _).trans (c j)
  rw [← φ.map_zero, ← hv]
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul, c']

end ArtinSoluble.C.Gal.Pole
