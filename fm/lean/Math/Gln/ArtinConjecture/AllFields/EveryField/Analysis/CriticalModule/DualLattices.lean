import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Specialisation
noncomputable section
namespace ArtinAllFields.EF.An.Overconvergence
open ArtinSoluble ArtinSoluble.L IsLocalRing Iwasawa
variable {p : ℕ} {O R : Type} [CommRing O] [CommRing R]

theorem exists_dual {T : Type} [Fintype T] (M : Submodule ℤ (T → ℤ)) {P : ℤ} (h : ∀ v, P • v ∈ M) :
    ∃ (n : ℕ) (m d : Fin n → T → ℤ), (∀ j, m j ∈ M) ∧ (∀ j, ∀ v ∈ M, P ∣ ∑ t, d j t * v t) ∧
      ∀ (Ω : T → R) t, P * Ω t = ∑ j, (∑ t, d j t * Ω t) * m j t := by
  classical
  obtain ⟨n, b⟩ := M.basisOfPid (Pi.basisFun ℤ T)
  let δ (t : T) : M := ⟨_, h (Pi.single t 1)⟩
  refine ⟨n, (b · |>.1), fun j t => b.repr (δ t) j, fun j => (b j).2, fun j v hv => ⟨b.repr ⟨v, hv⟩ j, ?_⟩, fun Ω t => ?_⟩
  · have : ∑ t, v t • δ t = P • (⟨v, hv⟩ : M) := by ext t; simp [δ, Pi.single_apply, mul_comm]
    simpa only [map_sum, map_smul, Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm (v _)] using congrArg (b.repr · j) this
  have e (u : T) : ∑ j, (b.repr (δ u) j : R) * (b j).1 t = (δ u).1 t := by
    conv_rhs => rw [← b.sum_repr (δ u)]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  simp only [Finset.sum_mul, mul_right_comm _ (Ω _)]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, e]
  simp [δ, Pi.single_apply]

theorem smod {a b : R} {e : ℕ} : a ≡ b [SMOD (Ideal.span {(p : R)} ^ e • ⊤ : Submodule R R)] ↔ (p : R) ^ e ∣ a - b := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem eq_zero [c : PComplete p R] {a : R} (h : ∀ e : ℕ, (p : R) ^ e ∣ a) : a = 0 := c.out.haus a fun e => smod.2 (by simpa using h e)

variable [hp : Fact p.Prime]

theorem cancel [IsAddTorsionFree R] {a b : R} (h : p * a = p * b) : a = b := nsmul_right_injective hp.out.ne_zero (by simpa using h)

theorem exists_forms [Algebra O R] [IsAddTorsionFree R] [cO : PComplete p O] (hm : (Ideal.span {(p : O)}).IsMaximal) (T : Finset R) (e : ℕ) :
    ∃ (n : ℕ) (l : Fin n → R →ₗ[O] O) (z : Fin n → R), ∀ v ∈ T, (p : R) ^ e ∣ v - ∑ i, l i v • z i := by
  classical
  obtain ⟨I, L, s1, i1⟩ : ∃ (I : Type) (L : (I →₀ O) →ₗ[O] R), (∀ r, ∃ c, (p : R) ∣ r - L c) ∧ ∀ c, (p : R) ∣ L c → ∀ i, (p : O) ∣ c i := by
    set 𝔪 := Ideal.span {(p : O)}
    let _ := Ideal.Quotient.field 𝔪
    obtain ⟨I, b⟩ := Module.Free.exists_basis (O ⧸ 𝔪) (R ⧸ 𝔪.map (algebraMap O R))
    choose z hz using fun i => Ideal.Quotient.mk_surjective (b i)
    have key (c : I →₀ O) (i) : b.repr (Ideal.Quotient.mk _ (Finsupp.linearCombination O z c)) i = Ideal.Quotient.mk _ (c i) := by
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add _ _ a b => simp only [map_add, Finsupp.add_apply, a, b]
      | single j a =>
        rw [Finsupp.linearCombination_single, Algebra.smul_def, ← Ideal.Quotient.mk_smul_mk_quotient_map_quotient, hz, map_smul]
        by_cases h : j = i <;> simp [h]
    have dv (r : R) : (p : R) ∣ r ↔ Ideal.Quotient.mk (𝔪.map (algebraMap O R)) r = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton, map_natCast]
    refine ⟨I, Finsupp.linearCombination O z, fun r => ?_, fun c h i => ?_⟩
    · obtain ⟨c, hc⟩ := Finsupp.mapRange_surjective _ (map_zero _) (Ideal.Quotient.mk_surjective (I := 𝔪)) (b.repr (Ideal.Quotient.mk _ r))
      exact ⟨c, by rw [dv, map_sub, sub_eq_zero]; exact b.ext_elem fun i => by rw [key, ← hc]; rfl⟩
    · rw [← Ideal.Quotient.eq_zero_iff_dvd, ← key, (dv _).1 h]; simp
  have sm (e : ℕ) (c) : L ((p : O) ^ e • c) = (p : R) ^ e * L c := by rw [map_smul, Algebra.smul_def]; simp
  have su (r : R) (e : ℕ) : ∃ c, (p : R) ^ e ∣ r - L c := by
    induction e with
    | zero => simp
    | succ e ih =>
      obtain ⟨c, x, h⟩ := ih
      obtain ⟨c', y, k⟩ := s1 x
      exact ⟨c + (p : O) ^ e • c', y, by rw [map_add, sm]; linear_combination h + (p : R) ^ e * k⟩
  have inj (e : ℕ) : ∀ c, (p : R) ^ e ∣ L c → ∀ i, (p : O) ^ e ∣ c i := by
    induction e with
    | zero => simp
    | succ e ih =>
      rintro c ⟨x, h⟩ i
      choose d hd using i1 c ⟨p ^ e * x, by rw [h]; ring⟩
      obtain ⟨c', rfl⟩ : ∃ c', c = (p : O) ^ 1 • c' := ⟨∑ i ∈ c.support, .single i (d i), by
        simp only [Finset.smul_sum, Finsupp.smul_single, pow_one, smul_eq_mul, ← hd]; exact c.sum_single.symm⟩
      rw [sm] at h
      rw [pow_succ', pow_one]
      exact mul_dvd_mul_left _ (ih c' ⟨x, cancel (p := p) (by linear_combination h)⟩ i)
  choose c hc using su
  have cmp {r c c'} {e : ℕ} (h : (p : R) ^ e ∣ r - L c) (k : (p : R) ^ e ∣ r - L c') (i) : (p : O) ^ e ∣ c i - c' i :=
    inj e (c - c') (by simpa using k.sub h) i
  have ex (i r) : ∃ l, ∀ (e : ℕ) c, (p : R) ^ e ∣ r - L c → (p : O) ^ e ∣ c i - l := by
    obtain ⟨l, h⟩ := cO.out.prec (f := fun e => c r e i) fun {a b} le => smod.2 (cmp (hc r a) ((pow_dvd_pow _ le).trans (hc r b)) i)
    exact ⟨l, fun e c' k => by simpa using (cmp k (hc r e) i).add (smod.1 (h e))⟩
  choose l hl using ex
  have lin (i) (a b : O) (x y) : l i (a • x + b • y) = a * l i x + b * l i y := sub_eq_zero.1 <| eq_zero (p := p) fun e => by
    have := hl i (a • x + b • y) e (a • c x e + b • c y e) (by
      rw [map_add, map_smul, map_smul, add_sub_add_comm, ← smul_sub, ← smul_sub]; exact (dvd_smul_of_dvd _ (hc _ _)).add (dvd_smul_of_dvd _ (hc _ _)))
    refine ((((hl i x e _ (hc _ _)).mul_left a).add ((hl i y e _ (hc _ _)).mul_left b)).sub this).trans (dvd_of_eq ?_)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  let S := T.biUnion fun v => (c v e).support
  refine ⟨S.card, fun i => ⟨⟨l (S.equivFin.symm i), fun x y => by simpa using lin _ 1 1 x y⟩, fun a x => by simpa using lin _ a 0 x 0⟩,
    fun i => L (.single (S.equivFin.symm i) 1), fun v hv => ?_⟩
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [S.equivFin.symm.sum_comp fun i => l i v • L (.single i 1), S.sum_coe_sort fun i => l i v • L (.single i 1), ← sub_add_sub_cancel v (L (c v e))]
  refine (hc v e).add ?_
  rw [← (c v e).sum_single, Finsupp.sum_of_support_subset _ (s := S) (Finset.subset_biUnion_of_mem (fun v => (c v e).support) hv) _ (by simp), map_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  rw [← Finsupp.smul_single_one, map_smul, ← sub_smul, Algebra.smul_def]
  exact Dvd.dvd.mul_right (by simpa using map_dvd (algebraMap O R) (hl i v e _ (hc v e))) _

variable (p) in
theorem rees [IsNoetherianRing R] [IsAddTorsionFree R] (I : Ideal R) : ∃ c : ℕ, ∀ j k x, (p : R) ^ j * x ∈ I ^ (c * j + k) → x ∈ I ^ k := by
  obtain ⟨c, h⟩ := I.exists_pow_inf_eq_pow_smul (Ideal.span {(p : R)})
  have one (k x) (m : (p : R) * x ∈ I ^ (c + k)) : x ∈ I ^ k := by
    have := (h (c + k) (by omega)).le (Submodule.mem_inf.2 ⟨by simpa using m, Ideal.mem_span_singleton.2 (dvd_mul_right (p : R) x)⟩)
    rw [Nat.add_sub_cancel_left] at this
    obtain ⟨y, hy, e⟩ := Ideal.mem_mul_span_singleton.1 (Ideal.mul_mono_right inf_le_right this)
    exact cancel (p := p) ((mul_comm _ _).trans e) ▸ hy
  refine ⟨c, fun j => ?_⟩
  induction j with
  | zero => simp
  | succ j ih => exact fun k x m => one k x (ih _ _ (by rwa [← mul_assoc, ← pow_succ, ← add_assoc]))

variable {G : Type} [CommGroup G] [TopologicalSpace G]

scoped instance instIsAddTorsionFreeIwasawa [IsAddTorsionFree R] : IsAddTorsionFree (Iwasawa R G) := ⟨fun n h x y e => Iwasawa.ext fun U => by
  ext g
  have := congrArg (fun x => (proj U x).coeff g) e
  simp only [map_nsmul] at this
  exact nsmul_right_injective h this⟩

variable [IsFiniteZpModule p G] {E : Edge p G} [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] [PComplete p R] [IsAddTorsionFree R]

variable (R) in
theorem over_div (hD : E.D = ⊤) (a r : ℕ) : ∃ r', ∀ x : E.𝔸 R,
    (∀ e : ℕ, ∃ y : E.𝔸 R, y.Over r r ∧ (p : E.𝔸 R) ^ (a * e + e) ∣ (p : E.𝔸 R) ^ (a * e) * x - y) → x.Over r' r' := by
  obtain ⟨c, hc⟩ := rees p (maximalIdeal (Iwasawa R E.D₀))
  have Z := E.coord R hD
  refine ⟨r * (c * a + 2), fun x h => Z.over_iff.2 fun k n lt => ?_⟩
  obtain ⟨y, o, w, e⟩ := h (k + 1)
  have sm (j : ℕ) (x) : Z.coeff n ((p : E.𝔸 R) ^ j * x) = (p : Iwasawa R E.D₀) ^ j * Z.coeff n x := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]
  have m := Ideal.pow_le_pow_right (Nat.le_succ _) (Z.over_iff.1 o (c * (a * (k + 1)) + (k + 1)) n (lt_of_le_of_lt (Int.add_le_add_left (Int.ofNat_le.2 (by nlinarith [Nat.zero_le (r * k)])) _) lt))
  rw [show y = (p : E.𝔸 R) ^ (a * (k + 1)) * (x - (p : E.𝔸 R) ^ (k + 1) * w) by linear_combination -e, sm, map_sub, sm] at m
  exact (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (PComplete.mem_maximalIdeal p _) _))).1 (hc _ _ _ m)

variable [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] [PComplete p O] [Algebra O R] [IsLocalHom (algebraMap O R)]
  (hO : maximalIdeal O = .span {(p : O)}) (hR : ∀ a ∈ maximalIdeal R, ∃ n : ℕ, (p : R) ∣ a ^ n)
include hO hR

variable (G) in
theorem descend : ∃ c : ℕ, ∀ k (x : Iwasawa O G), mapCoeff G (algebraMap O R) x ∈ maximalIdeal _ ^ (c * k) → x ∈ maximalIdeal _ ^ k := by
  obtain ⟨l, u⟩ : ∃ l : R →ₗ[O] O, IsUnit (l 1) := by
    obtain ⟨n, l, z, h⟩ := exists_forms (p := p) (O := O) (hO ▸ inferInstance) {(1 : R)} 1
    by_contra! k
    have := Ideal.mem_of_dvd _ (h 1 (by simp)) (Ideal.pow_mem_of_mem _ (PComplete.mem_maximalIdeal p R) 1 one_pos)
    exact (Submodule.sub_mem_iff_left (maximalIdeal R) (sum_mem fun i _ => by
      rw [Algebra.smul_def]; exact Ideal.mul_mem_right _ _ (map_nonunit (algebraMap O R) _ (k (l i))))).1 this isUnit_one
  obtain ⟨c, hc⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal (Iwasawa R G)) (J := (maximalIdeal _).map (mapCoeff G (algebraMap O R))) (by
    rw [maximalIdeal_eq (p := p)]
    refine sup_le (Ideal.map_le_iff_le_comap.2 fun a ha => (hR a ha).imp fun n h => ?_) (augIdeal_le.2 fun g _ => Ideal.le_radical ?_)
    · exact Ideal.mem_of_dvd _ (by simpa using map_dvd (algebraMap R (Iwasawa R G)) h) (Ideal.mem_map_of_mem _ (PComplete.mem_maximalIdeal p (Iwasawa O G)))
    · simpa using Ideal.mem_map_of_mem (mapCoeff G (algebraMap O R)) (I := maximalIdeal _) (x := of O g - 1) (by rw [maximalIdeal_eq (p := p), mem_adicIdeal (p := p)]; simp))
    (IsNoetherian.noetherian _)
  refine ⟨c, fun k x m => ?_⟩
  have e := mapAdd_mapCoeff_mul (G := G) (algebraMap O R) l.toAddMonoidHom fun a b => by simp [← Algebra.smul_def]
  have key (J : Ideal (Iwasawa O G)) (y) (m : y ∈ J.map (mapCoeff G (algebraMap O R))) : ∀ z, mapAdd G l.toAddMonoidHom (y * z) ∈ J := by
    induction m using Submodule.span_induction with
    | mem y h => obtain ⟨x, h, rfl⟩ := h; exact fun z => e x z ▸ J.mul_mem_right _ h
    | zero => simp
    | add _ _ _ _ a b => exact fun z => by rw [add_mul, map_add]; exact add_mem (a z) (b z)
    | smul a y _ b => exact fun z => by rw [smul_eq_mul, mul_comm a, mul_assoc]; exact b _
  rw [pow_mul] at m
  have := key (maximalIdeal _ ^ k) _ (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono hc k m) (algebraMap R _ 1)
  rw [e, mapAdd_algebraMap] at this
  exact (Ideal.mul_unit_mem_iff_mem _ (u.map _)).1 this

theorem over_descend (hD : E.D = ⊤) (r : ℕ) : ∃ r', ∀ x : E.𝔸 O, (E.spec (algebraMap O R) x).Over r r → x.Over r' r' := by
  obtain ⟨c, hc⟩ := descend E.D₀ hO hR
  refine ⟨r * (c + 1), fun x h => (E.coord O hD).over_iff.2 fun k n lt => hc _ _ ?_⟩
  rw [← (E.coord O hD).coeff_map (E.coord R hD) (E.extends_spec (algebraMap O R)) (mapCoeff _ (algebraMap O R)) (by simp) fun s => (push_mapCoeff _ _ s).symm]
  exact Ideal.pow_le_pow_right (Nat.le_succ _) ((E.coord R hD).over_iff.1 h _ n (lt_of_le_of_lt (Int.add_le_add_left (Int.ofNat_le.2 (by nlinarith [Nat.zero_le (r * k)])) _) lt))

end ArtinAllFields.EF.An.Overconvergence
