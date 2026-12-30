import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Kernel.Fractions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Kernel.Schwartz
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Kernel.RelativeCochains
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ThetaCocycle
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.TraceDuality
noncomputable section
open Matrix Filter Topology
namespace ArtinSoluble.L.Op.Ker
set_option linter.unusedSectionVars false
open C.Rec Loc
open Z.K (cob herm Frac gauss push)
variable {p : ℕ} [hp : Fact p.Prime] {k J I : Type} [Field k] [NumberField k] [Fintype J] [DecidableEq J]
  [Nonempty J] {𝔈 : Curve p} (Q : Quad p k 𝔈) (s : Bool) {d d' : ℕ} {𝔠 : Cut p} {φ ψ : (J → k) → ℤ}
open Dual (ev)
open scoped ComplexOrder

def sqf (σ : k →+* ℂ) (χ : J → k) : Matrix J J ℂ := vecMulVec (σ ∘ χ) (star (σ ∘ χ))

theorem herm_squareForm (σ : k →+* ℂ) (χ : J → k) (z w) : herm (sqf σ χ) z w = (σ ∘ χ ⬝ᵥ z) * star (σ ∘ χ ⬝ᵥ w) := by
  simp only [herm, sqf, dotProduct, mulVec, star_sum, Finset.sum_mul, vecMulVec_apply, Pi.star_apply, star_mul']
  simp only [Finset.mul_sum, mul_assoc, mul_left_comm (z _)]

theorem herm_vecMul (σ : k →+* ℂ) (χ : J → k) (A : Matrix J J k) (z w) :
    herm (sqf σ χ) (A.map σ *ᵥ z) (A.map σ *ᵥ w) = herm (sqf σ (χ ᵥ* A)) z w := by
  simp only [herm_squareForm, dotProduct_mulVec, show σ ∘ (χ ᵥ* A) = σ ∘ χ ᵥ* A.map σ from funext (σ.map_vecMul A χ)]

theorem exists_gens (χ : J → k) : ∃ v : J → k, ∀ j, Pi.single j 1 - χ j • v ∈ kr χ := by
  obtain rfl | h := eq_or_ne χ 0
  · simp
  obtain ⟨i, h : χ i ≠ 0⟩ := Function.ne_iff.1 h
  exact ⟨Pi.single i (χ i)⁻¹, by simp [h]⟩

theorem isForm_squareForm (σ : k →+* ℂ) (χ : J → k) : IsForm σ (kr χ) (sqf σ χ) := by
  refine ⟨posSemidef_vecMulVec_self_star _, fun z => ?_⟩
  rw [herm_squareForm, mul_eq_zero, star_eq_zero, or_self]
  refine ⟨fun h => ?_, fun h => (Submodule.span_le (p := kr (σ ∘ χ))).2 ?_ h⟩
  · obtain ⟨v, hv⟩ := exists_gens χ
    have h : ∑ j, z j * σ (χ j) = 0 := (dotProduct_comm _ _).trans h
    rw [show z = ∑ j, z j • σ ∘ (Pi.single j 1 - χ j • v) by
      ext i; simp [mul_sub, Pi.single_apply, ← mul_assoc, ← Finset.sum_mul, h]]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hv j, rfl⟩)
  · rintro _ ⟨x, h, rfl⟩
    exact (σ.map_dotProduct χ x).symm.trans ((map_eq_zero σ).2 h)

theorem exists_scale (σ : k →+* ℂ) {χ χ' : J → k} (h : kr χ = kr χ') : ∃ c : ℝ, 0 < c ∧ sqf σ χ' = (c : ℂ) • sqf σ χ := by
  have key {χ χ' : J → k} (h : kr χ = kr χ') : ∃ c : k, χ' = c • χ := (exists_gens χ).elim fun v hv =>
    ⟨χ' ⬝ᵥ v, funext fun j => by simpa [sub_eq_zero, mul_comm] using h.le (hv j)⟩
  obtain ⟨c, rfl⟩ := key h
  obtain rfl | c0 := eq_or_ne c 0
  · exact ⟨1, by simp [show χ = 0 by simpa using key h.symm]⟩
  refine ⟨Complex.normSq (σ c), by simpa, ?_⟩
  rw [← Complex.mul_conj]
  ext i j; simp [sqf, vecMulVec_apply, mul_mul_mul_comm]

def th (H : J → Matrix J J ℂ) (φ : (J → k) → ℤ) (x : Data p J d d') : ℂ_[p] := Q.ι (gauss H (x.fr Q s φ))

section
variable {Q s} {U : J → Submodule k (J → k)} {H H' : J → Matrix J J ℂ} (hH : ∀ i, IsForm (Q.emb s) (U i) (H i))

theorem th_act (γ : GL J k) (h : ∀ i z w, herm (H' i) (γ.val.map (Q.emb s) *ᵥ z) (γ.val.map (Q.emb s) *ᵥ w) = herm (H i) z w)
    (x : Data p J d d') : th Q s H' φ x = th Q s H (φ ∘ γ.val.mulVec) (x.act Q s γ) := by
  rw [th, ← x.push_fr Q s γ, gauss_push (γ.map (Q.emb s)) h, th]

include hH

theorem th_rel (h : iInf U ≠ ⊥) (x : Data p J d d') : th Q s H φ x = 0 := by rw [th, gauss_degenerate hH h, map_zero]

theorem th_sum [Fintype I] {φ : I → (J → k) → ℤ} (h : ∀ a, Good 𝔠 (Set.range U) (φ a)) (c : I → ℂ) (x : I → Data p J d d') :
    Q.ι (gauss H (∑ a, c a • (x a).fr Q s (φ a))) = ∑ a, Q.ι (c a) * th Q s H (φ a) (x a) := by
  simp only [th, ← map_mul, ← map_sum]
  exact congrArg Q.ι (gauss_sum Q.rank (not_real Q s) hH (fun a => thetaAdmissible_mul_component Q (h a).thetaAdmissible_of_good (x a).cc) c _ _)

theorem th_add (h : Good 𝔠 (Set.range U) φ) (h' : Good 𝔠 (Set.range U) ψ) (x : Data p J d d') :
    th Q s H (φ + ψ) x = th Q s H φ x + th Q s H ψ x := by
  have : x.fr Q s (φ + ψ) = x.fr Q s φ + x.fr Q s ψ := funext₂ fun z u => by
    obtain ⟨l, rfl⟩ | n := em (∃ l, Q.emb s ∘ l = z)
    exacts [by simp [Data.fr_apply, add_mul], by simp [Data.fr_eq_zero Q s _ _ n]]
  rw [th, this]
  simpa using th_sum (𝔠 := 𝔠) hH (φ := ![φ, ψ]) (Fin.forall_fin_two.2 ⟨h, h'⟩) 1 fun _ => x

theorem fac_th (h : Good 𝔠 (Set.range U) φ) : th (d := d) (d' := d') Q s H φ ∈ fac Q.ι Data.fn :=
  Data.fac_of_fr Q s (φ := φ) <| fac_of_rel fun t c e => by
    rw [← Finset.sum_coe_sort] at e ⊢
    rw [← th_sum hH fun _ => h, e]
    simp [gauss, Z.K.gaussAt]

end

theorem th_cob {U : I → Submodule k (J → k)} {H : I → Matrix J J ℂ} {t : List I} (hH : ∀ i ∈ t, IsForm (Q.emb s) (U i) (H i))
    (h : Good 𝔠 (subs U t) φ) (x : Data p J d d') : cob (ofTup fun u => th Q s (H ∘ u) φ x) t = 0 := by
  obtain l | l := ne_or_eq t.length (Fintype.card J + 1)
  · exact cob_eq_zero fun _ _ _ => ofTup_ne (by omega) _
  obtain ⟨v, rfl⟩ := Z.K.exists_ofFn l
  rw [show subs U (.ofFn v) = Set.range (U ∘ v) by ext; simp [subs, -List.ofFn_succ]] at h
  rw [Z.K.cob_ofFn, ← Q.ι.map_zero, ← gauss_cob Q.rank (not_real Q s) (Fintype.equivFin J) (H := H ∘ v)
    (fun i => hH _ (List.mem_ofFn.2 ⟨i, rfl⟩)) (thetaAdmissible_mul_component Q h.thetaAdmissible_of_good x.cc) x.P x.R, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show List.ofFn (fun j => v (i.succAbove j)) = tup fun j => v (i.succAbove (Fintype.equivFin J j)) by simp [tup]]
  simp [th, Data.fr, Function.comp_def]

theorem dense {L : Dual Q J} (h : ∀ {d d'} (x : Data p J d d'), ev (x.vec Q s) L = 0) : L = 0 := by
  refine Dual.inj (EllipticFunctions.eq_zero_of_cls 𝔈 s (C := 1) (fun a => witt_le (L.mem a)) 0 0 0 fun n r _ _ => ?_)
  have p0 : 0 < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hp.out.pos)
  refine (congrArg (M.pair _) ?_).trans (h (.prod (fun i => Data.isCc_ball (pow_pos p0 (n i)) 0) r 0 rfl rfl))
  simp [Data.vec, Quad.vec, Data.prod, Function.comp_def, ind, EllipticFunctions.ball, Pi.one_def]

def Val (Ω : ℂ_[p]) (χ : J → J → k) (φ : (J → k) → ℤ) (L : Dual Q J) : Prop :=
  ∀ ⦃d d'⦄ (x : Data p J d d'), ev (x.vec Q s) L = Q.per Ω (d + Fintype.card J) d' * th Q s (fun i => sqf (Q.emb s) (χ i)) φ x

open Classical in
def sc (Ω : ℂ_[p]) (u : J → FramedVertex k J) (φ : (J → k) → ℤ) : Dual Q J :=
  if h : ∃ L χ, (∀ i, (u i).U = kr (χ i)) ∧ Val Q s Ω χ φ L then h.choose else 0

def sczechCocycle (Ω : ℂ_[p]) (t : List (FramedVertex k J)) (φ : (J → k) → ℤ) : Dual Q J := ofTup (sc Q s Ω · φ) t

variable {Q s} {Ω : ℂ_[p]} {χ : J → J → k} {L L' : Dual Q J} {u : J → FramedVertex k J}

theorem Val.sc_eq (h : Val Q s Ω χ φ L) (e : ∀ i, (u i).U = kr (χ i)) : sc Q s Ω u φ = L := by
  have ex : ∃ L χ, (∀ i, (u i).U = kr (χ i)) ∧ Val Q s Ω χ φ L := ⟨L, χ, e, h⟩
  obtain ⟨χ', e', h'⟩ := ex.choose_spec
  choose c hc H using fun i => exists_scale (Q.emb s) ((e i).symm.trans (e' i))
  refine (dif_pos ex).trans (sub_eq_zero.1 (dense Q s fun x => ?_))
  rw [map_sub, h x, h' x, funext H, th, gauss_scale _ hc, th, sub_self]

theorem sc_zero (h : ¬ ∃ χ : J → J → k, ∀ i, (u i).U = kr (χ i)) : sc Q s Ω u φ = 0 := dif_neg fun ⟨_, χ, e, _⟩ => h ⟨χ, e⟩

theorem Val.rel (h : ⨅ i, kr (χ i) ≠ ⊥) : Val Q s Ω χ φ 0 := fun _ _ x => by
  rw [th_rel (fun i => isForm_squareForm _ (χ i)) h, map_zero, mul_zero]

theorem Val.add (h : Val Q s Ω χ φ L) (h' : Val Q s Ω χ ψ L') (a : Good 𝔠 (Set.range fun i => kr (χ i)) φ)
    (b : Good 𝔠 (Set.range fun i => kr (χ i)) ψ) : Val Q s Ω χ (φ + ψ) (L + L') := fun _ _ x => by
  rw [th_add (fun i => isForm_squareForm _ (χ i)) a b, map_add, h x, h' x, mul_add]

theorem Val.smul {γ : GL J k} (h : Val Q s Ω (χ · ᵥ* γ.val) (φ ∘ γ.val.mulVec) L) : Val Q s Ω χ φ (γ • L) := fun _ _ x => by
  rw [Dual.ev_smul, Data.pull_vec, h, th_act γ fun i => herm_vecMul _ (χ i) _]

theorem good_vecMul (a : Good 𝔠 (Set.range fun i => kr (χ i)) φ) (γ : GL J k) :
    Good 𝔠 (Set.range fun i => kr (χ i ᵥ* γ.val)) (φ ∘ γ.val.mulVec) := by
  simpa only [← Set.range_comp', comap_ker_dotProduct] using good_comp a γ

variable {μ : (k → ℤ) → Pole p Unit → ℂ_[p]} (hμ : Q.IsEis s Ω μ)
include hμ

theorem val_prod {φ : J → k → ℤ} (h : ∀ i, Good 𝔠 (∅ : Set (Submodule k k)) (φ i)) :
    ∃ L, Val Q s Ω (Pi.single · 1) (fun x => ∏ i, φ i (x i)) L ∧ Dual.val L = fun a => ∏ i, μ (φ i) (subPole (fun _ => i) a) := by
  let L : Dual Q J := .mk (fun a => ∏ i, μ (φ i) (subPole (fun _ => i) a)) fun a => prod_mem fun i _ => hμ.witt _ _
  have g := good_prod h
  simp only [axes, ← ker_dotProduct_single] at g
  refine ⟨L, fun d d' x => sub_eq_zero.1 (Data.eq_zero Q x (sub_mem (Data.fac_vec Q s L)
    (Submodule.smul_mem _ (Q.per Ω (d + Fintype.card J) d') (fac_th (s := s) (fun i => isForm_squareForm _ _) g))) ?_), rfl⟩
  rintro Ψ hΨ r j rfl rfl
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero]
  refine (pair_prod (fun i => hμ.witt (φ i)) (β := fun i => univariateClassicalVector 𝔈 s (Q.ι ∘ Ψ i) (r i) (j i)) fun a => ?_).trans ?_
  · let e := Homeomorph.funUnique Unit (Q2 p)
    have c (i : J) : IsCc fun y : Unit → Q2 p => Ψ i (y ()) := ⟨(hΨ i).smooth.comp_continuous e.continuous, (hΨ i).compact.comp_homeomorph e⟩
    have o (i : J) := ok Q s (c i) (.X () ^ j i)
    have := Curve.cls_pi o (fun i => .X () ^ r i) a
    simpa [Data.vec, Quad.vec, Data.prod, univariateClassicalVector, Function.comp_def] using this
  have e (i : J) : sqf (Q.emb s) (Pi.single i 1) = .single i i 1 := by
    ext a b; simp [sqf, vecMulVec_apply, Matrix.single_apply, Pi.single_apply]; grind
  simp only [fun i => hμ.val _ (h i).thetaAdmissible_of_good _ (hΨ i).smooth (hΨ i).compact, th, e, Data.fr, Data.prod, ← Finset.prod_mul_distrib,
    Function.comp_apply, Int.cast_prod]
  rw [gauss_prod Q.rank (not_real Q s) fun i => isDiv Q (h i).thetaAdmissible_of_good (hΨ i)]
  simp only [Quad.val1, Quad.per, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, map_prod,
    Finset.sum_add_distrib, Fintype.card_eq_sum_ones]

theorem exists_val (a : Good 𝔠 (Set.range fun i => kr (χ i)) φ) : ∃ L, Val Q s Ω χ φ L := by
  obtain e | e := ne_or_eq (⨅ i, kr (χ i)) ⊥
  · exact ⟨0, .rel e⟩
  obtain ⟨γ, hγ⟩ := exists_axes e
  have a := good_vecMul a γ
  simp only [hγ, ker_dotProduct_single] at a
  obtain ⟨L, h⟩ := axes_ind (S := fun φ => ∃ L, Val Q s Ω (Pi.single · 1) φ L) a (fun φ h => (val_prod hμ h).imp fun _ => And.left)
    fun φ ψ a b ⟨_, h⟩ ⟨_, h'⟩ => by simp only [axes, ← ker_dotProduct_single] at a b; exact ⟨_, h.add h' a b⟩
  exact ⟨γ • L, .smul (by rwa [funext hγ])⟩

theorem eqv_sczechCocycle : Eqv 𝔠 (.id (GL J k)) FramedVertex.U (sczechCocycle Q s Ω) := by
  refine .ofTup (fun u φ ψ a b => ?_) (fun γ u φ a => ?_) fun u φ a => ?_
  · obtain n | ⟨χ, e⟩ := em' (∃ χ : J → J → k, ∀ i, (u i).U = kr (χ i))
    · simp only [sc_zero n, add_zero]
    simp only [e] at a b
    obtain ⟨L, h⟩ := exists_val hμ a
    obtain ⟨L', h'⟩ := exists_val hμ b
    rw [h.sc_eq e, h'.sc_eq e, (h.add h' a b).sc_eq e]
  · obtain n | ⟨χ, e⟩ := em' (∃ χ : J → J → k, ∀ i, (γ • u i).U = kr (χ i))
    · rw [sc_zero n, sc_zero, smul_zero]
      exact fun ⟨χ, e⟩ => n ⟨_, fun i => (congrArg (Submodule.map _) (e i)).trans (map_ker_dotProduct _ γ)⟩
    simp only [e] at a
    obtain ⟨L, h⟩ := exists_val hμ (good_vecMul a γ)
    rw [h.smul.sc_eq e, MonoidHom.id_apply, h.sc_eq fun i => (map_eq_iff.1 (e i)).trans (comap_ker_dotProduct _ _)]
  · obtain n | ⟨χ, e⟩ := em' (∃ χ : J → J → k, ∀ i, (u i).U = kr (χ i))
    · exact sc_zero n
    simp only [e] at a
    exact (Val.rel a).sc_eq e

theorem sczechCocycle_prod (γ : J → GL J k) {φ : J → k → ℤ} (h : ∀ i, Good 𝔠 (∅ : Set (Submodule k k)) (φ i)) (a) :
    Dual.val (sczechCocycle Q s Ω (tup fun i => ⟨γ i, LinearMap.ker (LinearMap.proj i)⟩) fun x => ∏ i, φ i (x i)) a =
      ∏ i, μ (φ i) (subPole (fun _ => i) a) := by
  obtain ⟨L, v, e⟩ := val_prod hμ h
  rw [sczechCocycle, ofTup_apply_tup, v.sc_eq fun i => (ker_dotProduct_single i).symm, e]

theorem sczechCocycle_vec {v : I → FramedVertex k J} {H : I → Matrix J J ℂ} {t : List I} (h : ∀ i ∈ t, ∃ χ, (v i).U = kr χ ∧ H i = sqf (Q.emb s) χ)
    (a : Good 𝔠 (subs (fun i => (v i).U) t) φ) (x : Data p J d d') :
    ev (x.vec Q s) (sczechCocycle Q s Ω (t.map v) φ) = Q.per Ω (d + Fintype.card J) d' * ofTup (fun u => th Q s (H ∘ u) φ x) t := by
  obtain l | ⟨u, rfl⟩ := length_ne_card_or_eq_tup J t
  · simp [sczechCocycle, ofTup_ne, l]
  choose χ e e' using fun j => h _ (mem_tuple_iff.2 ⟨j, rfl⟩)
  simp only [subs_tup_eq_range, e] at a
  obtain ⟨L, h⟩ := exists_val hμ a
  simp only [sczechCocycle, map_tup_eq_tup_comp, ofTup_apply_tup, Function.comp_def, e', h.sc_eq e, h x]

theorem sczechCocycle_closed (t : List (FramedVertex k J)) (φ) (a : Good 𝔠 (subs FramedVertex.U t) φ) (h : Hyper t) : cob (sczechCocycle Q s Ω · φ) t = 0 := by
  choose! χ e using h
  refine dense Q s fun {d d'} x => ?_
  rw [Z.K.map_cob, ← mul_zero (Q.per Ω (d + Fintype.card J) d'),
    ← th_cob Q s (H := fun i => sqf (Q.emb s) (χ i)) (fun i h => e i h ▸ isForm_squareForm _ _) a x, ← Z.K.cob_mul]
  refine Z.K.cob_congr fun t' l _ => ?_
  simpa only [List.map_id] using sczechCocycle_vec hμ (v := id) (H := fun i => sqf (Q.emb s) (χ i)) (fun i h => ⟨_, e i (l h), rfl⟩) (face a l) x

end ArtinSoluble.L.Op.Ker
