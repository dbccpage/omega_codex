import Gln.ArtinConjecture.AllFields.PatchedComplexes.Cyclicity.Ring
import Gln.ArtinConjecture.AllFields.RigidSpaces.Etale
namespace ArtinAllFields.CyclicPatchedModules.Thickenings
open IsLocalRing Ideal
open ArtinAllFields.CyclicPatchedModules.OneModule₂ (mem_eq self_mem)
variable {B R R₀ ι : Type} [CommRing B] [CommRing R] [CommRing R₀] {p q : ℕ}

theorem map_sup' {f : B →+* R} {b : Ideal B} {x} : b.map f ⊔ span {f x} = (b ⊔ span {x}).map f := by rw [Ideal.map_sup, map_span, Set.image_singleton]

theorem flat_mem [IsLocalRing R] {g : B →+* R} (flat : g.Flat) {I : Ideal B} {x : B} (h : g x ∈ I.map g) : ∃ s ∉ (maximalIdeal R).comap g, s * x ∈ I := by
  by_contra no
  exact (maximalIdeal R).one_notMem (map_comap_le (LocalRingTheory.colon_map flat (x := x) (b := I) (z := 1)
    (fun s m => by_contra fun k => no ⟨s, k, by rwa [mul_comm]⟩) (by rwa [mul_one])))

theorem of_memAt [IsLocalRing R] {g : B →+* R} {I : Ideal B} {x : B} : (∃ s ∉ (maximalIdeal R).comap g, s * x ∈ I) → g x ∈ I.map g :=
  fun ⟨s, u, m⟩ => (unit_mul_mem_iff_mem _ (not_not.1 u)).1 (g.map_mul s x ▸ mem_map_of_mem g m)

theorem krull [IsLocalRing R] [IsNoetherianRing R] {I J : Ideal R} (le : J ≤ maximalIdeal R) {x} (h : ∀ k : ℕ, x ∈ I ⊔ J ^ (k + 1)) : x ∈ I := by
  refine Ideal.Quotient.eq_zero_iff_mem.1 ((J.iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ I)
    (ne_top_of_le_ne_top IsPrime.ne_top' le)).le ((Submodule.mem_iInf _).2 fun k => ?_))
  rw [smul_top_eq_map]
  exact mem_quotient_iff_mem_sup.2 (sup_comm I _ ▸ sup_le_sup_left (pow_le_pow_right k.le_succ) I (h k))

theorem quot_local [IsLocalRing R] {I : Ideal R} (le : I ≤ maximalIdeal R) : IsLocalRing (R ⧸ I) ∧ IsLocalHom (Ideal.Quotient.mk I) :=
  have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top IsPrime.ne_top' le)
  ⟨.of_surjective' _ Ideal.Quotient.mk_surjective, .of_surjective _ Ideal.Quotient.mk_surjective⟩

theorem sup_eq {I J X : Ideal R} (e : I.map (Ideal.Quotient.mk X) = J.map (Ideal.Quotient.mk X)) : I ⊔ X = J ⊔ X := by
  rwa [map_eq_iff_sup_ker_eq_of_surjective _ Ideal.Quotient.mk_surjective, mk_ker] at e

variable (p) in
structure Line (N I P : Ideal R) (t : R) : Prop where
  gen : I ≤ N ⊔ span {t}
  kill : P * span {t} ≤ N
  ann : ∀ (k : ℕ) r, t * r ∈ N ⊔ span {(p : R) ^ (k + 1)} → r ∈ P ⊔ span {(p : R) ^ (k + 1)}

theorem Line.mul_mem {N I P J : Ideal R} {t r} (h : Line p N I P t) (m : t ∈ I) (k : r ∈ P ⊔ J) : r * t ∈ N ⊔ J * I :=
  ((Ideal.sup_mul ..).le.trans (sup_le_sup h.kill (mul_mono_right ((span_singleton_le_iff_mem _).2 m)))) (mul_mem_mul k (mem_span_singleton_self t))

variable [IsLocalRing R] [IsNoetherianRing R]

section
variable {u dL : ι → R} {σ a : ι} {𝔯 𝔞 K I P : Ideal R} {L L' : R} (h : IsStep p q u σ 𝔯 𝔞 L L' dL) (hr : IsRoot p q (u σ))
  (d : IsSimple p σ 𝔯 L L' dL) (un : IsUnit (dL a)) (m : u a ∈ I) (lo : I ≤ 𝔯) (hi : 𝔯 ≤ K) (hP : K ⊔ span {L} ⊔ span {q * L'} = P)
include h hr d un m lo hi hP

theorem line : Line p (𝔞 ⊔ K * I) I P (u a) := by
  obtain ⟨γ, hγ⟩ := LocalRingTheory.first_gen h.1 un (h.u_mem σ)
  have qu := h.quot a un
  have gen : I ≤ 𝔞 ⊔ span {u a} := lo.trans (le_sup_left.trans qu.ge)
  have an := (h.ann hr d un hγ).1
  set ν := ∑ i ∈ Finset.range q, (1 + u σ) ^ i
  have ga := h.gamma a γ un hγ
  rw [LocalRingTheory.sup_span_insert, LocalRingTheory.sup_span_insert] at ga
  have e : 𝔯 ⊔ span {L} ⊔ span {q * L'} = 𝔯 ⊔ span {L} ⊔ span {γ * ν} := by
    have z : u σ ∈ 𝔯 ⊔ span {L} := mem_sup_left (h.u_mem σ)
    generalize 𝔯 ⊔ span {L} = X at ga z
    replace ga := congrArg (Ideal.map (Ideal.Quotient.mk X)) ga
    simp only [Ideal.map_sup, map_quotient_self, bot_sup_eq, map_span, Set.image_singleton] at ga
    rw [sup_comm X, sup_comm X]
    refine sup_eq ?_
    rw [map_span, map_span]
    simp [ν, Ideal.Quotient.eq_zero_iff_mem.2 z, ← span_singleton_mul_span_singleton, ga, mul_comm]
  have e : P = K ⊔ (𝔞 ⊔ span {γ * ν}) := by
    rw [← hP, ← sup_eq_left.2 hi, sup_assoc K, sup_assoc K, e, ← qu, sup_eq_left.2 hi, sup_right_comm, ← sup_assoc K]
    exact OneModule₂.sup_of_mem (mem_sup_left (hi (lo m)))
  refine ⟨gen.trans (sup_le_sup_right le_sup_left _), ?_, fun k r mem => ?_⟩
  · rw [e, Ideal.sup_mul, sup_comm]
    exact sup_le_sup (by rw [mul_comm, span_singleton_mul_le_iff]; exact fun z => (an z).2) (mul_mono_right ((span_singleton_le_iff_mem _).2 m))
  have le : 𝔞 ⊔ K * I ≤ K * span {u a} ⊔ 𝔞 := sup_le le_sup_right ((mul_mono_right gen).trans (by
    rw [Ideal.mul_sup, sup_comm]; exact sup_le_sup_left (mul_le_inf.trans inf_le_right) _))
  obtain ⟨_, mx, y, hy, s⟩ := Submodule.mem_sup.1 (((sup_le_sup_right le _).trans (sup_assoc ..).le) mem)
  obtain ⟨x, hx, rfl⟩ := mem_mul_span_singleton.1 mx
  have := (LocalRingTheory.ann_mod an (LocalRingTheory.reg_pow (qu ▸ (LocalRingTheory.reg_swap hr.p_mem d.reg_p d.reg_L).2) (k + 1)) (r - x)).1 (mem_eq hy (by linear_combination -s))
  rw [e, sup_assoc K, sup_right_comm 𝔞]
  exact mem_eq (Submodule.add_mem_sup hx this) (by ring)

theorem law {w x y : R} {b c} (hw : IsUnit w) (hx : dL b - x * w ∈ P ⊔ span {(p : R)}) (hy : dL c - y * w ∈ P ⊔ span {(p : R)}) :
    u b * y - u c * x ∈ 𝔞 ⊔ K * I ⊔ span {(p : R)} * I := by
  have le : 𝔯 ⊔ span {(p : R), L} ≤ P ⊔ span {(p : R)} := by
    rw [LocalRingTheory.sup_span_insert, sup_right_comm, ← hP]; exact sup_le_sup_right (le_sup_of_le_left (sup_le_sup_right hi _)) _
  choose γ hγ using fun b => LocalRingTheory.first_gen h.1 un (h.u_mem b)
  have k {b x} (hx : dL b - x * w ∈ P ⊔ span {(p : R)}) := (line h hr d un m lo hi hP).mul_mem m (sub_mem (le (h.law a b _ (mem_sup_left (hγ b)))) hx)
  rw [← unit_mul_mem_iff_mem _ hw]
  exact mem_eq (add_mem (sub_mem (mul_mem_left _ (γ b) (k hy)) (mul_mem_left _ (γ c) (k hx)))
    (mem_sup_left (mem_sup_left (sub_mem (mul_mem_left _ (w * y) (hγ b)) (mul_mem_left _ (w * x) (hγ c)))))) (by ring)
end

omit [IsLocalRing R] [IsNoetherianRing R] in
theorem reg_mul {b J : Ideal R} {π c : R} (r : Reg b π) (h : Reg (b ⊔ span {π}) c) (k : Reg (b ⊔ J) c) (n : ℕ) : Reg (b ⊔ span {π} ^ n * J) c := by
  induction n with
  | zero => simpa
  | succ n ih =>
  rw [pow_succ', mul_assoc]
  generalize span {π} ^ n * J = J at ih
  intro y m
  obtain ⟨z, hz⟩ := OneModule₂.mem_sup.1 (h y (sup_le_sup_left (mul_le_inf.trans inf_le_left) b m))
  obtain ⟨v, hv, _, mx, e⟩ := Submodule.mem_sup.1 m
  obtain ⟨x, hx, rfl⟩ := mem_span_singleton_mul.1 mx
  have := r (c * z - x) (mem_eq (sub_mem hv (b.mul_mem_left c hz)) (by linear_combination -e))
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.1 (ih z (mem_eq (Submodule.add_mem_sup this hx) (by ring)))
  exact mem_eq (Submodule.add_mem_sup (add_mem hz (b.mul_mem_left π hs)) (mul_mem_mul (mem_span_singleton_self π) ht)) (by ring)

theorem reg_plus {b : Ideal R} {x π c : R} (hx : x ∈ maximalIdeal R) (r₁ : Reg b x) (r₂ : Reg (b ⊔ span {x}) π) (r₃ : Reg (b ⊔ span {x} ⊔ span {π}) c)
    (e k : ℕ) : Reg (b ⊔ span {π ^ e * x} ⊔ span {π ^ (e + k)}) c := by
  obtain ⟨s₁, s₂⟩ := LocalRingTheory.reg_swap hx r₁ r₂
  have := reg_mul (J := ⊤) r₂ r₃ (by simp [Reg]) k
  rw [sup_assoc] at this
  simpa only [mul_top, Ideal.mul_sup, span_singleton_pow, span_singleton_mul_span_singleton, pow_add, sup_assoc]
    using reg_mul s₁ (LocalRingTheory.reg_swap hx s₂ (by rwa [sup_right_comm])).1 this e

variable (hp : (p : R) ∈ maximalIdeal R)
include hp

theorem krull_p {I : Ideal R} {x} (h : ∀ k : ℕ, x ∈ I ⊔ span {(p : R) ^ (k + 1)}) : x ∈ I :=
  krull ((span_singleton_le_iff_mem _).2 hp) (by simpa only [span_singleton_pow])

variable [IsLocalRing R₀] {f : B →+* R} {f₀ : B →+* R₀} (fl : f₀.Flat) (cen : (maximalIdeal R₀).comap f₀ = (maximalIdeal R).comap f)
  {N : Ideal R} {N₀ : Ideal R₀} (zar : ∀ k : ℕ, ∃ Z : Ideal B, N₀ ⊔ span {(p : R₀) ^ (k + 1)} = Z.map f₀ ∧ N ⊔ span {(p : R) ^ (k + 1)} = Z.map f)
include fl cen zar

theorem carry (X Y : Ideal B) (le : X.map f₀ ≤ N₀ ⊔ Y.map f₀) : X.map f ≤ N ⊔ Y.map f := map_le_iff_le_comap.2 fun x m => mem_comap.2 <| krull_p hp fun k => by
  obtain ⟨Z, a, b⟩ := zar k
  rw [sup_right_comm, b, ← Ideal.map_sup]
  refine of_memAt (cen ▸ flat_mem fl ?_)
  rw [Ideal.map_sup, ← a, sup_right_comm]
  exact mem_sup_left (le (mem_map_of_mem _ m))

theorem Line.carry (fl' : f.Flat) {I P : Ideal B} {t} (h : Line p N₀ (I.map f₀) (P.map f₀) (f₀ t)) : Line p N (I.map f) (P.map f) (f t) := by
  have a := Thickenings.carry hp fl cen zar I (span {t})
  have b := Thickenings.carry hp fl cen zar (P * span {t}) ⊥
  simp only [Ideal.map_mul, map_span, Set.image_singleton, Ideal.map_bot, sup_bot_eq] at a b
  refine ⟨a h.gen, b h.kill, fun k r => ?_⟩
  obtain ⟨Z, a, b⟩ := zar k
  rw [b, ← map_natCast f, ← f.map_pow, map_sup']
  refine fun m => map_comap_le (LocalRingTheory.colon_map fl' (fun y m => mem_comap.2 (of_memAt (cen ▸ flat_mem fl ?_))) m)
  rw [← map_sup', f₀.map_pow, map_natCast]
  exact h.ann k _ (by rw [a, ← f₀.map_mul]; exact mem_map_of_mem _ m)

end ArtinAllFields.CyclicPatchedModules.Thickenings
