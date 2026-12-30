import Gln.ArtinConjecture.SolubleLayers.Lagrangians.TateCupProduct
import Gln.ArtinConjecture.SolubleLayers.Lagrangians.Inert
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.T
open Finset Cup Weil TensorProduct Function
variable {R ι : Type} [CommRing R] [LinearOrder ι] {n b : ℕ}

namespace Cup
variable {U M : ι → Type} {N : Type} [∀ q, CommGroup (U q)] [∀ q, AddCommGroup (M q)] [∀ q, Module R (M q)] [AddCommGroup N] [Module R N]
  (S : ∀ q, Representation R (U q) (M q)) (ζ : ∀ q, U q) {Q : Finset ι} (Λ : MultilinearMap R (fun q : Q => M q) N)
def orbit (y : ∀ q, M q) (g : ∀ q, U q) : N := Λ fun q => S q (g q) (y q)
variable (n) in
def tate (y : ∀ q, M q) : N := cup n (fun q => Pi.mulSingle q (ζ q)) Q.sort (orbit S Λ y)
def Invariant : Prop := ∀ y : ∀ q, M q, orbit S Λ y ζ = Λ fun q => y q

lemma exists_slot {q : ι} (hq : q ∈ Q) (y : ∀ q, M q) (g : ∀ q, U q) : ∃ l : M q →ₗ[R] N,
    ∀ x u, orbit S Λ (update y q x) (g * Pi.mulSingle q u) = l (S q u x) := by
  refine ⟨Λ.toLinearMap (fun q => S q (g q) (y q)) ⟨q, hq⟩ ∘ₗ S q (g q), fun x u => congrArg Λ (funext fun a => ?_)⟩
  rcases eq_or_ne a ⟨q, hq⟩ with rfl | h
  · simp
  · have k : a.1 ≠ q := fun e => h (Subtype.ext e)
    simp [h, k]
lemma orbit_norm {q : ι} (hq : q ∈ Q) {y : ∀ q, M q} {u : U q} (h : ∑ i ∈ range n, S q (u ^ i) (y q) = 0) (g : ∀ q, U q) :
    ∑ i ∈ range n, orbit S Λ y (g * Pi.mulSingle q u ^ i) = 0 := by
  obtain ⟨l, hl⟩ := exists_slot S Λ hq y g
  have e := hl (y q)
  rw [update_eq_self] at e
  simp only [← Pi.mulSingle_pow, e, ← map_sum, h, map_zero]
lemma orbit_stab {q : ι} (hq : q ∉ Q) (y : ∀ q, M q) (u : U q) : Pi.mulSingle q u ∈ stab (orbit S Λ y) :=
  fun g => congrArg Λ (funext fun a => by simp [ne_of_mem_of_not_mem a.2 hq])
variable {S ζ Λ}
lemma Invariant.stab (h : Invariant S ζ Λ) (y : ∀ q, M q) : ζ ∈ stab (orbit S Λ y) := fun g =>
  Eq.trans (by rw [mul_comm]; simp [orbit]) (h fun q => S q (g q) (y q))
lemma Invariant.prod (h : Invariant S ζ Λ) (y : ∀ q, M q) : ∏ q ∈ Q, Pi.mulSingle q (ζ q) ∈ Cup.stab (orbit S Λ y) := fun g =>
  Eq.trans (congrArg Λ (funext fun a => by simp [Finset.prod_pi_mulSingle])) (h.stab y g)

theorem tate_congr (hn : (n : R) = 0) (hQ : Even Q.card) (h : Invariant S ζ Λ) {y y' : ∀ q, M q}
    (hy : ∀ q, ∑ i ∈ range n, S q (ζ q ^ i) (y q) = 0) (hζ : ∀ q, ζ q ^ n = 1) (e : ∀ q, ∃ z, y' q = y q + (S q (ζ q) z - z)) :
    tate n S ζ Λ y' = tate n S ζ Λ y := by
  choose z hz using e
  have hy' : ∀ q, ∑ i ∈ range n, S q (ζ q ^ i) (y' q) = 0 := fun q => by
    simp only [hz, map_add, map_sub, sum_add_distrib, hy, ← Module.End.mul_apply, ← map_mul, ← pow_succ]
    rw [sum_range_sub fun i => S q (ζ q ^ i) (z q), hζ]; simp
  have key : ∀ s ⊆ Q, tate n S ζ Λ (s.piecewise y' y) = tate n S ζ Λ y := fun s hs => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert q s hq ih =>
      rw [insert_subset_iff] at hs
      rw [← ih hs.2, ← sub_eq_zero, tate, tate, cup_sub, piecewise_insert]
      refine Eq.trans (congrArg _ (funext fun g => ?_)) (cup_cobound (n := n) (t := fun q => Pi.mulSingle q (ζ q))
        (f := orbit S Λ (update (s.piecewise y' y) q (z q))) (fun x => by rw [← Nat.cast_smul_eq_nsmul R, hn, zero_smul]) hQ hs.1
        (fun a ha k => orbit_norm S Λ ha ?_) (h.prod _))
      · obtain ⟨l, hl⟩ := exists_slot S Λ hs.1 (s.piecewise y' y) g
        have h1 := fun x => hl x 1
        simp only [Pi.mulSingle_one, mul_one, map_one, Module.End.one_apply] at h1
        have h2 := h1 (s.piecewise y' y q)
        rw [update_eq_self] at h2
        rw [hl, h1, h1, h2, hz]; simp [hq]
      · rw [update_of_ne k, Finset.piecewise]; split_ifs; exacts [hy' a, hy a]
  rw [← key Q subset_rfl]; unfold tate orbit; simp
end Cup

variable (R n b) in
structure Vertex where
  (F W V E Ω Ω' : Type)
  [field : Field F] [star : StarRing F] [fin : Fintype F] [quad : Quad F]
  [w1 : AddCommGroup W] [w2 : Module F W] [w3 : Herm F W] [w4 : Fintype W]
  [v1 : AddCommGroup V] [v2 : Module F V] [v3 : Herm F V] [v4 : Fintype V]
  [e1 : AddCommGroup E] [e2 : Module F E] [e3 : Herm F E] [e4 : Fintype E]
  [o1 : AddCommGroup Ω] [o2 : Module R Ω] [o3 : AddCommGroup Ω'] [o4 : Module R Ω']
  hW : Module.finrank F W = 2 * b + 1
  hV : Module.finrank F V = 2 * b + 1
  T : Tens F W V E
  ψ : Psi F R
  ζ : unitary F
  order : orderOf ζ = n
  H : Heis E Ω ψ
  H' : Heis W Ω' ψ
  a : unitary F → Ω
  a' : unitary F → Ω'
  ha : Cocycle H.S a
  ha' : Cocycle H'.S a'
  k : ℕ
  r : Fin k → MaximalIsotropic F (V × F)
  reps : Weil.IsReps (Weil.refl V ζ) r
attribute [instance] Vertex.field Vertex.star Vertex.fin Vertex.quad Vertex.w1 Vertex.w2 Vertex.w3 Vertex.w4 Vertex.v1 Vertex.v2
  Vertex.v3 Vertex.v4 Vertex.e1 Vertex.e2 Vertex.e3 Vertex.e4 Vertex.o1 Vertex.o2 Vertex.o3 Vertex.o4

namespace Vertex
open scoped Classical
variable (D : Vertex R n b)
def h : D.Ω := hvec D.T D.H (∑ t, D.a t)
def h' : D.Ω := hvec D.T.flip D.H (∑ t, D.a t)
def cone : D.Ω ⊗[R] D.Ω' := ∑ i, phi D.T D.H D.H' D.ζ D.a D.a' (D.r i)
def kappa : D.Ω ⊗[R] D.Ω' := (exists_kappa D.T D.H D.H' D.hW D.hV D.ha D.ha').choose (1, Weil.refl D.V D.ζ)
def act (first : Prop) [Decidable first] : Representation R (unitary D.F) (D.Ω ⊗[R] D.Ω') :=
  (D.H.tensor D.H').snd.S.comp (if first then .id _ else invMonoidHom)
lemma act_apply (s : Prop) [Decidable s] (t : unitary D.F) : D.act s t = (D.H'.S (if s then t else t⁻¹)).lTensor D.Ω := by
  unfold act; split_ifs <;> exact D.H.snd_S D.H' _
lemma pow_eq_one : D.ζ ^ n = 1 := orderOf_dvd_iff_pow_eq_one.1 (dvd_of_eq D.order)
lemma norm_mark : ∑ i ∈ range n, D.H'.S (D.ζ ^ i) (D.a' D.ζ) = 0 := by rw [D.ha'.pow, D.pow_eq_one, D.ha'.one]
lemma norm_mark' : ∑ i ∈ range n, D.H'.S (D.ζ⁻¹ ^ i) (D.a' D.ζ) = 0 := by
  have e := sum_range_sub' (fun i => D.a' (D.ζ⁻¹ ^ i * D.ζ)) n
  simp only [pow_succ, inv_mul_cancel_right] at e
  simp only [D.ha'.act]; rw [e, inv_pow _ n, D.pow_eq_one]; simp
lemma exists_bound (s : Prop) [Decidable s] {x y : D.Ω ⊗[R] D.Ω'}
    (h : ∀ (M : Type) [AddCommGroup M] [Module R M] (π : D.Ω ⊗[R] D.Ω' →ₗ[R] M), (∀ x, π ((D.H'.S D.ζ).lTensor D.Ω x) = π x) → π x = π y) :
    ∃ z, x = y + (D.act s D.ζ z - z) := by
  obtain ⟨z, hz⟩ := (Submodule.Quotient.eq _).1 (h _ (LinearMap.range ((D.H'.S D.ζ).lTensor D.Ω - LinearMap.id)).mkQ
    fun x => (Submodule.Quotient.eq _).2 ⟨x, rfl⟩)
  rw [LinearMap.sub_apply, LinearMap.id_apply] at hz
  rw [act_apply]; split_ifs
  · exact ⟨z, by simp [hz]⟩
  · refine ⟨-(D.H'.S D.ζ).lTensor D.Ω z, ?_⟩
    rw [← D.H.snd_S] at hz
    rw [← D.H.snd_S, ← D.H.snd_S, map_neg, Representation.inv_self_apply, neg_sub_neg, hz]; simp
end Vertex

variable (R n b) in
structure Locus (Q J : Finset ι) where
  D : ι → Vertex R n b
  ϑ₁ : MultilinearMap R (fun q : J => (D q).Ω') R
  ϑ₂ : MultilinearMap R (fun q : ↥(Q \ J) => (D q).Ω') R
  inv₁ : Invariant (fun q => (D q).H'.S) (fun q => (D q).ζ) ϑ₁
  inv₂ : Invariant (fun q => (D q).H'.S) (fun q => (D q).ζ) ϑ₂
  norm₁ : tate n (fun q => (D q).H'.S) (fun q => (D q).ζ) ϑ₁ (fun q => (D q).a' (D q).ζ) = 1
  norm₂ : tate n (fun q => (D q).H'.S) (fun q => (D q).ζ) ϑ₂ (fun q => (D q).a' (D q).ζ) = 1
  Λ : MultilinearMap R (fun q : Q => (D q).Ω ⊗[R] (D q).Ω') (⨂[R] q : Q, (D q).Ω)
  Λ_tmul : ∀ (x : ∀ q, (D q).Ω) (y : ∀ q, (D q).Ω'),
    Λ (fun q => x q ⊗ₜ y q) = (ϑ₁ (fun q => y q) * ϑ₂ fun q => y q) • PiTensorProduct.tprod R fun q : Q => x q

namespace Locus
variable {Q J : Finset ι} (L : Locus R n b Q J)
def value (Q₀ : Finset ι) : ⨂[R] q : Q, (L.D q).Ω := tate n (fun q => (L.D q).act (q ∈ J)) (fun q => (L.D q).ζ) L.Λ
  fun q => if q ∈ J then if q ∈ Q₀ then (L.D q).kappa else (L.D q).cone else -(L.D q).cone
def kernels : ⨂[R] q : Q, (L.D q).Ω := PiTensorProduct.tprod R fun q => if q.1 ∈ J then (L.D q).h else (L.D q).h'

lemma orbit_tmul (x : ∀ q, (L.D q).Ω) (y : ∀ q, (L.D q).Ω') (g : ∀ q, unitary (L.D q).F) :
    orbit (fun q => (L.D q).act (q ∈ J)) L.Λ (fun q => x q ⊗ₜ y q) g =
      (orbit (fun q => (L.D q).H'.S) L.ϑ₁ y g * orbit (fun q => (L.D q).H'.S) L.ϑ₂ y g⁻¹) • PiTensorProduct.tprod R fun q : Q => x q := by
  have k : ∀ q : ↥(Q \ J), q.1 ∉ J := fun q => (mem_sdiff.1 q.2).2
  simp only [orbit, Vertex.act_apply, LinearMap.lTensor_tmul]
  rw [L.Λ_tmul x fun q => (L.D q).H'.S (if q ∈ J then g q else (g q)⁻¹) (y q)]; simp [k]

lemma invariant : Invariant (fun q => (L.D q).act (q ∈ J)) (fun q => (L.D q).ζ) L.Λ := fun y => by
  refine DFunLike.congr_fun (F := MultilinearMap R _ _) (f := L.Λ.compLinearMap fun q => (L.D q).act (q.1 ∈ J) (L.D q).ζ) (g := L.Λ) ?_ _
  refine MultilinearMap.ext_of_span_eq_top (g := fun (q : Q) (x : (L.D q).Ω × (L.D q).Ω') => x.1 ⊗ₜ[R] x.2)
    (fun q => by rw [← span_tmul_eq_top]; congr 1; ext; simp) fun x => ?_
  obtain ⟨x, rfl⟩ : ∃ x' : ∀ q, (L.D q).Ω × (L.D q).Ω', (fun q : Q => x' q) = x := ⟨fun q => if h : q ∈ Q then x ⟨q, h⟩ else 0, by simp⟩
  refine (L.orbit_tmul (fun q => (x q).1) (fun q => (x q).2) fun q => (L.D q).ζ).trans (.trans ?_ (L.Λ_tmul (fun q => (x q).1) fun q => (x q).2).symm)
  rw [L.inv₁, ← one_mul (_⁻¹), inv_mem (L.inv₂.stab _) 1]; simp [orbit]

theorem value_eq (hn : (n : R) = 0) (hQ : Even Q.card) (hJ : J ⊆ Q) (he : Even J.card) (Q₀ : Finset ι) :
    L.value Q₀ = ((-1) ^ (Q.card / 2) * sg Q J) • L.kernels := by
  have sgn : ∀ c : R, c ^ 2 = 1 → (PiTensorProduct.tprod R fun q : Q => if q.1 ∈ J then (L.D q).h else c • (L.D q).h) =
      PiTensorProduct.tprod R fun q : Q => (L.D q).h := fun c hc => by
    have e := (PiTensorProduct.tprod R).map_smul_univ (fun q : Q => if q.1 ∈ J then 1 else c) fun q : Q => (L.D q).h
    obtain ⟨k, hk⟩ : 2 ∣ (Q \ J).card := by have c := card_sdiff_add_card_eq_card hJ; grind
    rw [prod_coe_sort Q fun q => if q ∈ J then 1 else c, prod_ite, ← sdiff_eq_filter] at e
    simpa [hk, pow_mul, hc] using e
  rw [value, tate_congr hn hQ L.invariant (y := fun q => (if q ∈ J then (L.D q).h else (-1 : R) • (L.D q).h) ⊗ₜ (L.D q).a' (L.D q).ζ)
    (fun q => ?_) (fun q => (L.D q).pow_eq_one) fun q => ?_]
  · have fl : ∀ q, (L.D q).h' = (-1 : R) ^ b • (L.D q).h := fun q => hvec_flip_eq_neg_one_pow_smul _ _ (L.D q).hW (L.D q).hV (L.D q).ha.inv_sum
    simp only [kernels, fl]
    rw [tate, funext (L.orbit_tmul _ _), sgn _ (by simp), sgn _ (by rw [pow_right_comm]; simp)]
    refine (map_cup (M := R) (N := ⨂[R] q : Q, (L.D q).Ω) n _ (LinearMap.toSpanSingleton R _ (PiTensorProduct.tprod R fun q : Q => (L.D q).h)).toAddMonoidHom _
      fun g => orbit (fun q => (L.D q).H'.S) L.ϑ₁ (fun q => (L.D q).a' (L.D q).ζ) g *
        orbit (fun q => (L.D q).H'.S) L.ϑ₂ (fun q => (L.D q).a' (L.D q).ζ) g⁻¹).symm.trans ?_
    rw [cup_split hn hQ hJ he ⟨fun q hq => orbit_norm _ _ hq (L.D q).norm_mark, L.inv₁.prod _⟩ ⟨fun q hq g => ?_, fun g => ?_⟩
      (fun q hq => orbit_stab _ _ (mem_sdiff.1 hq).2 _ _) fun q hq => orbit_stab _ _ (by simp [hq]) _ _]
    · rw [← tate, ← tate, L.norm₁, L.norm₂, ← Int.cast_smul_eq_zsmul R]; simp [mul_comm]
    · simp only [mul_inv, ← inv_pow, ← Pi.mulSingle_inv]; exact orbit_norm _ _ hq (L.D q).norm_mark' _
    · rw [mul_inv]; exact inv_mem (L.inv₂.prod _) _
  · simp only [Vertex.act_apply, LinearMap.lTensor_tmul, ← tmul_sum, ← inv_pow]
    split_ifs
    · rw [Vertex.norm_mark, tmul_zero]
    · rw [Vertex.norm_mark', tmul_zero]
  · generalize L.D q = D
    obtain ⟨z, hz⟩ := D.exists_bound (q ∈ J) (x := D.cone) (y := D.h ⊗ₜ D.a' D.ζ) fun M _ _ =>
      partial_sum D.T D.H D.H' D.hW D.hV D.ha D.ha' (by rwa [D.order]) D.reps
    split_ifs
    · exact D.exists_bound _ ((exists_kappa D.T D.H D.H' D.hW D.hV D.ha D.ha').choose_spec.2 D.ζ)
    · exact ⟨z, hz⟩
    · exact ⟨-z, by rw [hz, neg_one_smul, neg_tmul, map_neg]; abel⟩
end Locus

def admissible (Q Q₀ : Finset ι) : Finset (Finset ι) := {J ∈ Q.powerset | Even J.card ∧ Q₀ ⊆ J}

variable (R n b) in
structure Localisation {A : Type} [Ring A] (P₂ P₁ : Finset ι → A) (Q Q₀ : Finset ι) where
  locus : ∀ J : admissible Q Q₀, Locus R n b Q J
  integral : ∀ J, (⨂[R] q : Q, ((locus J).D q).Ω) → A
  compose : ∀ J (c : ℤ), integral J (c • (locus J).kernels) = c • (P₂ (Q \ J) * P₁ J)
  total : ∑ J, integral J ((locus J).value Q₀) = 0

variable {A : Type} [Ring A] {P₂ P₁ : Finset ι → A}
theorem Localisation.identity {Q Q₀ : Finset ι} (G : Localisation R n b P₂ P₁ Q Q₀) (hn : (n : R) = 0) (hQ : Even Q.card) :
    ∑ J ∈ admissible Q Q₀, sg Q J • (P₂ (Q \ J) * P₁ J) = 0 := by
  rw [← ((isUnit_neg_one (α := ℤ)).pow (Q.card / 2)).smul_eq_zero, ← G.total, smul_sum, ← sum_coe_sort]
  refine sum_congr rfl fun J _ => ?_
  have h := mem_filter.1 J.2
  rw [Locus.value_eq _ hn hQ (mem_powerset.1 h.1) h.2.1, G.compose, mul_smul]

theorem wick_of_localisation (hn : (n : R) = 0)
    (G : ∀ Q : Finset ι, Even Q.card → 2 < Q.card → ∀ q ∈ Q, Localisation R n b P₁ P₁ Q {q}) : Wick P₁ :=
  fun Q h k q hq => by simpa [admissible] using (G Q h k q hq).identity hn h
theorem within_of_localisation (hn : (n : R) = 0) {d : ℕ}
    (G : ∀ Q : Finset ι, Even Q.card → d < Q.card → Localisation R n b P₂ P₁ Q ∅) : Within d P₂ P₁ :=
  fun Q h k => by simpa [admissible] using (G Q h k).identity hn h
end ArtinSoluble.T
