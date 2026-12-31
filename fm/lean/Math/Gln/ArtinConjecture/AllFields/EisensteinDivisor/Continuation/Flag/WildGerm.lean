import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Germ.Main
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Flag.NormalForm
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Flag.RowColumnOperations
import Gln.ArtinConjecture.SolubleLayers.Algebra.CommutativeAlgebra.AdicCompleteness
namespace ArtinAllFields.EisensteinContinuation₃.FlagBlowupChart
open Matrix IsLocalRing Eis
variable {Λ D U B X : Type} [CommRing Λ] [CommRing D] [CommRing B] [CommRing X] {h : ℕ} {S : Eis Λ U} {𝔶 : Ideal Λ} {ψ : Λ →+* D}
  {s : B →+* B} {y : Fin h → B} {I : Ideal B} {C C' : Matrix (Fin 2) (Fin 2) B} {a₁ : U} {φ : B →+* X} (G : S.Germ 0 𝔶 ψ φ)

theorem ideal_nil (τ : Fin 0 → B) : ideal τ = ⊥ := by simp
theorem rho_eq_zero (x : X) : G.ρ x = 0 ↔ G.t ∣ x := by
  rw [← RingHom.mem_ker, G.ker, ideal, range_cons_empty, Ideal.mem_span_singleton]
theorem lead (a : U) : φ (G.u a) = G.t * G.γ a := sub_eq_zero.1 ((ideal_nil _).le (G.lead a))

theorem memAt_max [IsLocalRing Λ] (e : 𝔶 = maximalIdeal Λ) (K : Ideal Λ) (x : Λ) : MemAt 𝔶 K x ↔ x ∈ K :=
  e ▸ ⟨fun ⟨_, u, h⟩ => (K.unit_mul_mem_iff_mem (not_not.1 u)).1 h, fun h => ⟨1, by simp, by simpa⟩⟩

theorem sq_le {N J K : Ideal B} (le : K ≤ N ⊔ J) : K * K ≤ N ⊔ J * J := by
  refine (Ideal.mul_mono le le).trans ?_
  rw [Ideal.sup_mul, Ideal.mul_sup J, ← sup_assoc]
  exact sup_le_sup_right (sup_le (Ideal.mul_le_inf.trans inf_le_left) (Ideal.mul_le_inf.trans inf_le_right)) _

variable [IsNoetherianRing B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B] [IsLocalRing Λ] [IsNoetherianRing X] [IsLocalRing X]
  {G} (W : G.Wild s y I C C' a₁)
include W

theorem order {m : ℕ} {b : B} (hb : G.t ^ m ∣ φ b) : b ∈ RingHom.ker φ ⊔ ideal G.u ^ m := by
  obtain ⟨γ', pos, iso⟩ := W.pos
  have : G.IsFun (φ b) := fun 𝔤 _ good => have := good.prime; regAt_map b
  obtain ⟨c, hc, e⟩ := this.exists_eq W.closed (iso.ample G.site G.isLaw pos.positive) (m := m) (Ideal.mem_sup_left (Ideal.mem_span_singleton.2 hb))
  rw [ideal_nil G.w, sup_bot_eq] at hc
  exact Submodule.mem_sup.2 ⟨b - c, by simp [e], c, hc, by simp⟩

theorem dvd_iff (b : B) : G.t ∣ φ b ↔ b ∈ RingHom.ker φ ⊔ ideal G.u :=
  ⟨fun h => by simpa using order W (m := 1) (b := b) (by simpa), fun h => Ideal.mem_span_singleton.1 <|
    sup_le (c := (Ideal.span {G.t}).comap φ) (Ideal.ker_le_comap φ) (ideal_le.2 fun a => Ideal.mem_comap.2 <| Ideal.mem_span_singleton.2 ⟨_, lead G a⟩) h⟩

theorem psi_iff (b : B) : ψ (G.π b) = 0 ↔ b ∈ RingHom.ker φ ⊔ ideal G.u := by rw [← G.comm, rho_eq_zero, dvd_iff W]

theorem entries (i j) : C.map G.π i j ∈ 𝔶 := by
  obtain ⟨_, m, -⟩ := W.coord
  refine W.closed.ge ?_
  fin_cases j
  · exact (ideal_le (K := (maximalIdeal Λ).comap G.π)).2 (fun i => m (.inl i)) (W.col i)
  · fin_cases i
    exacts [m (.inr 1), m (.inr 2)]

theorem presents : S.Presents 𝔶 (C.map G.π) (C'.map G.π) := let ⟨_, pos, _⟩ := W.pos; pos.presents

theorem psi_eq_zero (x : Λ) : ψ x = 0 ↔ x ∈ Ideal.span {G.π C.det, G.π (trace (C.adjugate * C') + S.q * C'.det)} := by
  have := (presents W).noeth
  have e := (presents W).memAt_eis (entries W) x
  simp only [memAt_max W.closed] at e
  refine Iff.trans ⟨fun h => ArtinSoluble.CA.mem_of_mem_sup_pow fun k => ?_, fun h => ?_⟩ (e.trans (by
    simp [det_fin_two, trace_fin_two, adjugate_fin_two, vecMul, dotProduct]))
  · have := (G.site.pow_dvd_iff k x).1 (h ▸ dvd_zero _)
    rw [memAt_max W.closed, Ideal.span_insert, sup_comm] at this
    exact sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).2
      (Ideal.pow_mem_pow (W.closed.le (G.site.le (Ideal.subset_span (.inl rfl)))) k)) _ this
  · obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 h
    simp [G.site.mapL, G.site.mapL']

theorem entry_notMem : G.π (C 0 0) ∉ maximalIdeal Λ ^ 2 := fun h => by
  obtain ⟨_, _, -, ind⟩ := (presents W).coord (entries W)
  rw [← W.closed] at h
  have := Ideal.mem_map_of_mem (algebraMap Λ (Localization.AtPrime 𝔶)) h
  rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal] at this
  exact ind ![0, 1, 0, 0, 0] (by simpa [Fin.sum_univ_succ] using this) 1 isUnit_one

theorem anti {x : B} (hx : x ∈ ideal y) : s x + x ∈ ideal y * ideal y := by
  have le : Ideal.span ((fun b => s b - b) '' I) ≤ ideal y := Ideal.span_le.2 (by rintro _ ⟨b, -, rfl⟩; exact W.sub_mem b)
  replace hx := W.coll hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨b, -, rfl⟩ := hx; simp [W.invol]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, add_add_add_comm]; exact add_mem ha hb
  | smul a x hx h =>
    convert add_mem (Ideal.mul_mem_left _ (s a) h) (neg_mem (Ideal.mul_mem_mul (W.sub_mem a) (le hx))) using 1
    simp; ring

theorem curve {J : Ideal B} (hJ : RingHom.ker φ ⊔ J = RingHom.ker φ ⊔ ideal G.u) : ∃ 𝔢 : Ideal B, (∀ b ∈ I, s b = b → b ∈ 𝔢) ∧
    𝔢.IsPrime ∧ RingHom.ker φ ≤ 𝔢 ∧ ¬ J ≤ 𝔢 ∧ (∀ b ∈ 𝔢, S.q * b ∈ RingHom.ker φ ⊔ J ⊔ ideal y) ∧ ideal y ≤ 𝔢 ⊔ J ∧
    (∃ l ∈ 𝔢 ⊔ J, C.det - S.q * l ∈ 𝔢 ⊔ J * J) ∧ J ≤ Ideal.span {C 0 0, C 1 0} ⊔ (𝔢 ⊔ maximalIdeal B * J) := by
  obtain ⟨𝔢, prime, le, nle, sI, det, con⟩ := W.curve
  have le' : RingHom.ker φ ≤ 𝔢 := (Ideal.ker_le_comap φ).trans le
  have zero {b} (e : ψ (G.π b) = 0) : b ∈ 𝔢 ⊔ J := sup_le_sup_right le' _ (hJ.ge ((psi_iff W b).1 e))
  have hI : I ≤ 𝔢 ⊔ J := fun b hb => zero (by rw [W.I_le hb, map_zero])
  have inv (b) (hb : b ∈ I) (e : s b = b) : b ∈ 𝔢 := e ▸ Ideal.mem_comap.1 (sI hb)
  have hy : ideal y ≤ 𝔢 ⊔ J := W.coll.trans (Ideal.span_le.2 (by
    rintro _ ⟨b, hb, rfl⟩; exact Ideal.sub_mem _ (Ideal.mem_sup_left (sI hb)) (hI hb)))
  refine ⟨𝔢, inv, prime, le', fun h => nle (hI.trans (sup_le le_rfl h)), fun b hb => ?_, hy,
    ⟨s (trace (C.adjugate * C') + S.q * C'.det), ?_, ?_⟩, ?_⟩
  · have := con b hb
    rw [sup_comm, ← map_ideal] at this
    obtain ⟨a, x, hx', e⟩ := Ideal.mem_span_singleton_sup.1 this
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ G.π_onto).1 hx'
    refine Submodule.mem_sup.2 ⟨S.q * b - x, hJ.ge ((psi_iff W _).1 ?_), x, hx, by simp⟩
    simp [← e, L₁, G.site.mapL, G.site.mapL']
  · exact (Submodule.sub_mem_iff_left _ (zero ((psi_eq_zero W _).2 (Ideal.subset_span (.inr rfl))))).1 (hy (W.sub_mem _))
  · have : C.det ∈ ideal y := det_fin_two C ▸ sub_mem (Ideal.mul_mem_right _ _ (W.col 0)) (Ideal.mul_mem_left _ _ (W.col 1))
    convert sub_mem (sq_le hy (anti W this)) (Ideal.mem_sup_left det) using 1
    simp only [det_fin_two, Matrix.add_apply, Matrix.smul_apply]
    simp [trace_fin_two, adjugate_fin_two, vecMul, dotProduct]; ring
  · obtain ⟨T, hT, e, gen⟩ := W.gen
    let K := Ideal.span {C 0 0, C 1 0} ⊔ (𝔢 ⊔ maximalIdeal B * J)
    have eK : 𝔢 ≤ K := le_sup_left.trans le_sup_right
    have : maximalIdeal B * ideal y ≤ 𝔢 ⊔ maximalIdeal B * J :=
      (Ideal.mul_mono_right hy).trans ((Ideal.mul_sup ..).trans_le (sup_le_sup_right (Ideal.mul_le_inf.trans inf_le_right) _))
    have TK : T ∈ K := (Submodule.sub_mem_iff_left _ (eK (sI hT))).1 (sup_le_sup_left this _ e)
    have IK : I ≤ K := gen.trans (sup_le (Ideal.span_le.2 (Set.insert_subset TK fun b hb => eK (inv b hb.1 hb.2))) (le.trans eK))
    exact le_sup_right.trans (hJ.trans_le (sup_le (le'.trans eK) (ideal_le.2 fun a => IK (W.u_mem a))))

theorem exists_U [Algebra B D] (alg : ∀ b, algebraMap B D b = G.ρ (φ b)) (d : Fin 3 → D)
    (hd : ∀ M : Submodule B D, (∀ a, G.ρ (G.γ a) ∈ M) ↔ ∀ i, d i ∈ M) :
    ∃ V : Fin 3 → B, RingHom.ker φ ⊔ ideal V = RingHom.ker φ ⊔ ideal G.u ∧
      ∀ (a b : B) i j, a • d i + b • d j = 0 → a * V i + b * V j ∈ RingHom.ker φ ⊔ ideal V * ideal V := by
  have ex : ∀ i, ∃ b x, φ b = G.t * x ∧ G.ρ x = d i := (hd
    { carrier := {d | ∃ b x, φ b = G.t * x ∧ G.ρ x = d}
      zero_mem' := ⟨0, 0, by simp⟩
      add_mem' := by rintro _ _ ⟨b, x, e, rfl⟩ ⟨b', x', e', rfl⟩; exact ⟨b + b', x + x', by simp [e, e', mul_add]⟩
      smul_mem' := by rintro c _ ⟨b, x, e, rfl⟩; exact ⟨c * b, φ c * x, by simp [e, mul_left_comm, Algebra.smul_def, alg]⟩ }).1
    fun a => ⟨_, _, lead G a, rfl⟩
  choose V x hV hx using ex
  have two {b} (x) (e : φ b = G.t * x) (h : G.ρ x = 0) : b ∈ RingHom.ker φ ⊔ ideal G.u * ideal G.u :=
    sq (ideal G.u) ▸ order W (by rw [e, sq]; exact mul_dvd_mul_left _ ((rho_eq_zero G x).1 h))
  have max : ideal G.u ≤ maximalIdeal B := ideal_le.2 fun a => le_maximalIdeal (RingHom.ker_ne_top _) (W.I_le (W.u_mem a))
  have le : ideal G.u ≤ RingHom.ker φ ⊔ ideal V := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) (max.trans (maximalIdeal_le_jacobson _)) (ideal_le.2 fun a => ?_)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 ((hd (.span B (Set.range d))).2 (fun i => Submodule.subset_span ⟨i, rfl⟩) a)
    rw [sup_right_comm]
    refine Submodule.mem_sup.2 ⟨_, two (G.γ a - ∑ i, φ (c i) * x i) ?_ ?_, _, Ideal.mem_span_range_iff_exists_fun.2 ⟨c, rfl⟩, sub_add_cancel _ _⟩
    · simp [lead, hV, Fin.sum_univ_three]; ring
    · simp [← hc, hx, Algebra.smul_def, alg]
  refine ⟨V, le_antisymm (sup_le le_sup_left (ideal_le.2 fun i => (dvd_iff W _).1 ⟨_, hV i⟩)) (sup_le le_sup_left le), fun a b i j e => ?_⟩
  exact sup_le le_sup_left (sq_le le) (two (φ a * x i + φ b * x j) (by simp [hV]; ring) (by simpa [hx, Algebra.smul_def, alg] using e))

theorem exists_form : ∃ n : Form G.π (RingHom.ker φ) y S.p, RingHom.ker φ ⊔ ideal n.U = RingHom.ker φ ⊔ ideal G.u ∧
    (∀ b ∈ I, s b = b → b ∈ n.𝔢) ∧ ∀ 𝔤 : Ideal B, 𝔤.IsPrime → n.ev ≤ 𝔤 → (S.p : B) ∈ 𝔤 → n.r₁ ∉ 𝔤 → S.Good (𝔤.map G.π) := by
  obtain ⟨γ', pos, iso⟩ := W.pos
  obtain ⟨k, hk⟩ := S.pow
  have := pos.presents.noeth
  have := G.site.dom
  have := isNoetherianRing_of_surjective _ _ _ G.ρ_onto
  have : IsPrecomplete (maximalIdeal Λ) Λ := map_maximalIdeal_of_surjective _ G.π_onto ▸ ArtinSoluble.CA.isPrecomplete_map _ _ G.π_onto
  have : IsAdicComplete (maximalIdeal Λ) Λ := {}
  obtain ⟨T, h₁, h₂, s₁, s₂⟩ := iso.exact W.closed G.site G.isLaw pos (entries W)
  letI := (ψ.comp G.π).toAlgebra
  have alg (b) : algebraMap B D b = ψ (G.π b) := rfl
  obtain ⟨y₁, y₂, r₁, r₂, d, ass, m₂, m₂', same, hL, hL', e₁, e₂, e₃, span⟩ :=
    normal C C' S.q (by simp [hk, G.site.prime.ne_zero]) W.unit T h₁ (by
      rw [← h₂]; congr 1; ext
      simp only [map_apply, Matrix.add_apply, Matrix.smul_apply]; simp [alg])
  obtain ⟨V, hV, rel⟩ := exists_U W (fun b => (G.comm b).symm) d fun M => by
    have mul (x) {d} (hd : d ∈ M) : ψ x * d ∈ M := by obtain ⟨b, rfl⟩ := G.π_onto x; exact M.smul_mem b hd
    refine Iff.trans ⟨fun h i j => ?_, fun h a => ?_⟩ (span M)
    · obtain ⟨r, e⟩ := s₂ i j
      exact e ▸ M.sum_mem fun a _ => mul _ (h a)
    · obtain ⟨P, e : G.ρ (G.γ a) = _⟩ := s₁ a
      simp only [e, trace, diag_apply, mul_apply]
      exact M.sum_mem fun i _ => M.sum_mem fun j _ => mul _ (h _ _)
  obtain ⟨𝔢, inv, prime, le, not_le, contains, coll, det, gen⟩ := curve W hV
  have y₁_mem : y₁ ∈ ideal y := Ideal.mem_of_dvd _ ass.symm.dvd (W.col 0)
  have y₂_mem : y₂ ∈ ideal y := Ideal.span_le.2 (Set.pair_subset (W.col 0) (W.col 1)) m₂
  let n : Form G.π (RingHom.ker φ) y S.p :=
    { q := S.q, y₁, y₂, r₁, r₂, ω := C'.det, U := V, 𝔢, onto := G.π_onto, pow := ⟨k, by simp [hk]⟩, y₂_mem, prime, le, not_le, contains, coll
      rel₁ := rel _ _ _ _ e₁, rel₂ := rel _ _ _ _ e₂, rel₃ := rel _ _ _ _ e₃
      det := hL ▸ det
      eis := fun b => by rw [hV, ← psi_iff W, psi_eq_zero W, hL, hL']
      coord := coord_congr W.coord rfl fun R _ g => by
        rw [Sum.forall, Sum.forall]
        refine and_congr_right fun h => ?_
        have := same R (g.comp G.π) (map_zero_of_mem (τ := y) _ h y₁_mem) (map_zero_of_mem (τ := y) _ h y₂_mem)
        simp only [Fin.forall_fin_succ]
        exact and_congr_right' (and_assoc.symm.trans ((and_congr_left' this).trans and_assoc))
      y₁_eq := by
        obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 y₁_mem
        refine ⟨c, hc, not_forall_not.1 fun h => entry_notMem W (Ideal.mem_of_dvd _ (map_dvd G.π ass.dvd) ?_)⟩
        simp only [← hc, map_sum, map_mul, sq]
        exact sum_mem fun i _ => Ideal.mul_mem_mul ((map_mem_max G.π_onto).2 (h i)) (W.coord.2.1 (.inl i))
      gen := sup_le_sup_right (Ideal.span_le.2 (Set.pair_subset (s := (Ideal.span {y₁, y₂} : Set B))
        (Ideal.mem_of_dvd _ ass.dvd (Ideal.subset_span (.inl rfl))) m₂')) _ (gen (mem_ideal V 0)) }
  refine ⟨n, hV, inv, fun 𝔤 _ ev hp hr => ?_⟩
  have ker := n.ker_le.trans (le_sup_left.trans ev)
  have prime := Ideal.map_isPrime_of_surjective G.π_onto ker
  have back {b} (hb : G.π b ∈ 𝔤.map G.π) : b ∈ 𝔤 := sup_le le_rfl ker ((Ideal.comap_map_of_surjective' _ G.π_onto 𝔤).le hb)
  have zero {x} (e : ψ x = 0) : x ∈ 𝔤.map G.π := by
    obtain ⟨b, rfl⟩ := G.π_onto x
    exact Ideal.mem_map_of_mem _ (ev (Ideal.mem_sup_left (hV.ge ((psi_iff W b).1 e))))
  have hJ : S.J ≤ 𝔤.map G.π := Ideal.span_le.2 (Set.insert_subset (by simpa using Ideal.mem_map_of_mem G.π hp)
    (Set.pair_subset (zero G.site.mapL) (zero G.site.mapL')))
  rw [(pos.presents.mono ((le_maximalIdeal prime.ne_top).trans W.closed.ge) hJ).good_iff]
  by_contra! all
  have := same _ (Ideal.Quotient.mk 𝔤)
  simp only [Ideal.Quotient.eq_zero_iff_mem] at this
  exact hr ((this (ev (n.y_le y₁_mem)) (ev (n.y_le y₂_mem))).1
    ⟨back (by simpa [adjugate_fin_two] using all 0 1), back (by simpa [adjugate_fin_two] using all 0 0)⟩).1
end ArtinAllFields.EisensteinContinuation₃.FlagBlowupChart
