import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.KatzZero
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Lowering.HeckeWordOnStage
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.RankOneLetters
open CategoryTheory _root_.ArtinAllFields.Cx Ch Function
open Sh (Oper functionChainComplex)
open MC.MainConjecturePropagation MC.MainConjecturePropagation.KatzOperator
variable {p n : ℕ} [hp : Fact p.Prime] {K R M ι : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup M] [Module R M]

section
variable {H H' : Type*} [Ring H] [Ring H'] {r : H} {t : ι → H} {l : List ι}

def word (n : ℕ) (r : H) (t : ι → H) (l : List ι) : H := (l.map fun i => r * ∑ k ∈ .range n, t i ^ k).prod

theorem map_word {F : Type*} [FunLike F H H'] [RingHomClass F H H'] (f : F) : f (word n r t l) = word n (f r) (fun i => f (t i)) l := by
  simp only [word, map_list_prod, List.map_map, comp_def, map_mul, map_sum, map_pow]

theorem word_one (e : r * n = 1) : word n r (fun _ => 1) l = 1 := by simp [word, e]

theorem word_mem {P : Subsemiring H} (a : r ∈ P) (b : ∀ i, t i ∈ P) : word n r t l ∈ P :=
  list_prod_mem (List.forall_mem_map.2 fun i _ => mul_mem a (sum_mem fun k _ => pow_mem (b i) k))

theorem word_pair {P : Subsemiring (H × H')} {r' : H'} {t' : ι → H'} (a : (r, r') ∈ P) (b : ∀ i, (t i, t' i) ∈ P) : (word n r t l, word n r' t' l) ∈ P :=
  Set.mem_of_eq_of_mem (Prod.ext (map_word (r := (r, r')) (t := fun i => (t i, t' i)) (RingHom.fst H H')) (map_word (RingHom.snd H H'))).symm (word_mem a b)

theorem mul_word {H : Type*} [CommRing H] {r : H} {t : ι → H} {i} (m : i ∈ l) (o : t i ^ n = 1) : t i * word n r t l = word n r t l := by
  obtain ⟨c, e⟩ : _ ∣ word n r t l := List.dvd_prod (List.mem_map_of_mem m)
  rw [e]; linear_combination r * c * (geom_sum_mul (t i) n + o)

theorem form_word {N : Type} [AddCommGroup N] [Module R N] (m : M →ₗ[R] N) {r : R} (e : r * n = 1) {t : ι → Module.End R M} (h : ∀ i z, m (t i z) = m z) (z) :
    m (word n (algebraMap R _ r) t l z) = m z := by
  have k (i) (k : ℕ) (z) : m ((t i ^ k) z) = m z := by induction k <;> simp [pow_succ', *]
  unfold word
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons]
    simp only [Module.End.mul_apply, Module.algebraMap_end_apply, m.map_smul, LinearMap.sum_apply, map_sum m, k, ih, Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul R, smul_smul, e, one_smul]
end

theorem exists_quot [DifferentialGrading M] (h : IsDifferentialGraded R M) {J : Type} [Fintype ι] (o : ι → J) (b : J → M) (sum : ∀ y, ∃ (r : ι → R) (z : _), h.val 0 y = ∑ c, r c • b (o c) + d z) :
    ∃ π : M →ₗ[R] h.cx.homology 0, (∀ x, π (d x) = 0) ∧ (∀ z, z ∈ Submodule.span R (.range fun a => π (b a))) ∧
      ∀ f : Module.End R M, IsHom 0 f → (∀ x, H₀ (h.toHom h f) (π x) = π (f x)) ∧ ∀ k : Module.End R M, (∀ x, k x = -f x) → H₀ (h.toHom h k) = -H₀ (h.toHom h f) := by
  have top := exists_top (M := R) h.cx (ModuleCat.hom_ext (LinearMap.ext fun _ => (Pat.RankOne₂.cx_pos h one_pos).elim _ _))
  revert top
  generalize H₀ (Y := h.cx) = H
  generalize h.cx.homology 0 = N at H
  rintro ⟨π, sj, πd, nat, -⟩
  have nat' {f : Module.End R M} (k : IsHom 0 f) (x) : H (h.toHom h f) (π (Pat.RankOne₂.pr h 0 x)) = π (Pat.RankOne₂.pr h 0 (f x)) := by rw [nat, toHom_proj_degree_zero h k]
  have πd (x) : (π ∘ₗ Pat.RankOne₂.pr h 0) (d x) = 0 := (congrArg π (Pat.RankOne₂.differential_proj h (j := 0 - 1) (k := 0) rfl x).symm).trans (πd _)
  refine ⟨_, πd, sj.forall.2 fun y => ?_, fun f hf => ⟨nat' hf, fun k e => LinearMap.ext <| sj.forall.2 fun y => ?_⟩⟩
  · obtain ⟨r, z, e⟩ := sum y
    rw [← Pat.RankOne₂.proj_val_eq_self h y, ← π.comp_apply, e, map_add, πd, add_zero, map_sum]
    exact sum_mem fun c _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · obtain rfl : k = -f := LinearMap.ext e
    rw [← Pat.RankOne₂.proj_val_eq_self h y, nat' (f := -f) hf.neg, LinearMap.neg_apply, LinearMap.neg_apply, nat' hf, map_neg, map_neg]

structure IsCut (S : Set ι) (t : ι → Module.End R M) (w : ι → Rˣ) (e : Module.End R M) : Prop where
  hecke : ∀ v ∉ S, t v * e = algebraMap R _ (-(w v).1) * e
  cut : ∀ Z, ∃ s : R, e * Z * e = algebraMap R _ s * e
  form : ∀ (I : Ideal R) (m : M →ₗ[R] R ⧸ I), (∀ v ∉ S, ∀ z, m (t v z) = -(w v).1 • m z) → ∀ z, m (e z) = m z

theorem isCut_word {G J : Type} [CommGroup G] {S : Set ι} {t : ι → Module.End R M} {w : ι → Rˣ} (ρ : G →* Module.End R M) {z₀} {sh : ι → G}
    (sp : ∀ z, z ∈ Submodule.span R (.range (ρ · z₀))) (ht : ∀ v ∉ S, t v = -((w v).1 • ρ (sh v)))
    (ind : ∀ P : G → Prop, P 1 → (∀ a b, P a → P b → P (a * b)) → (∀ v ∉ S, P (sh v)) → ∀ c, P c) (o : ∀ c : G, c ^ n = 1) {r : R} (e : r * n = 1)
    {l : List J} {u : J → ι} (out : ∀ j, u j ∉ S) (all : ∀ v ∉ S, ∃ j ∈ l, sh (u j) = sh v) :
    IsCut S t w (word n (algebraMap R _ r) (fun j => algebraMap R _ (-((w (u j))⁻¹).1) * t (u j)) l) := by
  have fm (I : Ideal R) (m : M →ₗ[R] R ⧸ I) (h : ∀ v ∉ S, ∀ z, m (t v z) = -(w v).1 • m z) :=
    form_word m e (l := l) (t := fun j => algebraMap R _ (-((w (u j))⁻¹).1) * t (u j)) fun j z => by
      rw [Module.End.mul_apply, Module.algebraMap_end_apply, m.map_smul, h _ (out j), smul_smul, neg_mul_neg, Units.inv_mul, one_smul]
  have q : MonoidAlgebra.lift R _ G ρ (word n (algebraMap R _ r) (fun j => MonoidAlgebra.of R G (sh (u j))) l) =
      word n (algebraMap R _ r) (fun j => algebraMap R _ (-((w (u j))⁻¹).1) * t (u j)) l := by
    simp only [map_word, AlgHom.commutes, MonoidAlgebra.lift_of, ht _ (out _), ← Algebra.smul_def, neg_smul_neg, smul_smul, Units.inv_mul, one_smul]
  have fix := ind (fun c => MonoidAlgebra.of R G c * word n (algebraMap R _ r) (fun j => MonoidAlgebra.of R G (sh (u j))) l = word n (algebraMap R _ r) (fun j => MonoidAlgebra.of R G (sh (u j))) l)
    (by rw [map_one, one_mul]) (fun a b x y => by rw [map_mul, mul_assoc, y, x]) fun v h => by
      obtain ⟨j, m, e⟩ := all v h
      rw [← e]; exact mul_word (t := fun j => MonoidAlgebra.of R G (sh (u j))) m (by rw [← map_pow, o, map_one])
  generalize word (H := Module.End R M) n _ _ l = E at *
  have a (c) : ρ c * E = E ∧ E * ρ c = E := by
    rw [← q, ← MonoidAlgebra.lift_of (R := R) ρ, ← map_mul, ← map_mul, fix, mul_comm, fix, and_self]
  have b (z) : ∃ s : R, s • E z₀ = E z := Submodule.mem_span_singleton.1 <|
    (Submodule.span_le (p := .comap E (.span R {E z₀}))).2 (Set.range_subset_iff.2 fun c => Submodule.subset_span (LinearMap.congr_fun (a c).2 z₀)) (sp z)
  refine ⟨fun v h => by rw [ht v h, ← neg_smul, smul_mul_assoc, (a _).1, Algebra.smul_def], fun Z => (b (Z (E z₀))).imp fun s h => LinearMap.ext fun z => ?_, fm⟩
  obtain ⟨c, k⟩ := b z
  simp only [Module.End.mul_apply, Module.algebraMap_end_apply]
  rw [← k, Z.map_smul, E.map_smul, ← h, smul_comm]

open ArtinAllFields.Zeta (latOne zetaOne)
open ArtinAllFields.Zeta.RankOneChains
open scoped ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients
variable [Algebra ℤ_[p] R] (X : Side p K) (S : Set (Pl K)) (χ ψ : (Af K)ˣ →* Rˣ) (δ : Fin 1 → (Af K)ˣ →* Rˣ)

def IsRep (U : Pl K → Module.End R M) : Prop := RankOneIdeal S χ ≤ Module.annihilator R M ∧ ∃ (ρ : Pic X S →* Module.End R M) (z₀ : M),
  (∀ z, z ∈ Submodule.span R (.range (ρ · z₀))) ∧ ∀ v ∉ S, U v = -((ψ (unif v) : R) • ρ (KatzOperator.shift v))

def StageHomologyZero : ModuleCat R := (functionChainComplex X S (X.principalSeriesAt R S δ) ∅).homology 0
def act : Oper 1 R X S →ₐ[R] Module.End R (StageHomologyZero X S δ) := (Sh.OperatorProjectors.hAlg 0 _).comp (Lw.onAlg X (X.principalSeriesAt R S δ))

theorem last : (functionChainComplex X S (X.principalSeriesAt R S δ) ∅).d 0 (0 + 1) = 0 :=
  (@ModuleCat.isZero_of_subsingleton _ _ _ (Pat.RankOne₂.cx_pos (Pat.isDG_ordinaryChains X S δ ∅) (k := 0 + 1) (by omega))).eq_of_tgt _ _

variable {S χ ψ δ}

theorem isRep_of (g : IsGlob p S χ ψ) (π : (X.one S χ).Ch →ₗ[R] M) (πd : ∀ x, π (d x) = 0) (t : GA K 1 → Module.End R M) (ht : ∀ a x, t a (π x) = π (tr X S χ a x))
    (sp : ∀ z, z ∈ Submodule.span R (.range fun a => π (gen X S χ a [default]))) (U : Pl K → Module.End R M) (hU : ∀ v ∉ S, U v = -t (KatzOperator.shift v)) : IsRep X S χ ψ U := by
  obtain ⟨e, he⟩ : ∃ e : GA K 1 → M, ∀ a v, π (gen X S χ a [v]) = e a :=
    ⟨fun a => π (gen X S χ a [default]), fun a v => by simpa [d_gen X g.ok, ArtinSoluble.Z.K.cob_cons, sub_eq_zero] using πd (gen X S χ a [default, v])⟩
  simp only [he] at sp
  have ext {f f' : Module.End R M} (h : ∀ a, f (e a) = f' (e a)) : f = f' := LinearMap.ext_on_range (Submodule.eq_top_iff'.2 sp) h
  have te (a b) : t a (e b) = e (a⁻¹ * b) := by rw [← he b default, ht, tr_gen X g.ok, he]
  have mv {γ : GeneralLinearOver K 1} {a b} (h : b⁻¹ * (X.emb γ * a) ∈ latOne p S) : (χ (part S (princ γ.det)) : R) • e b = e a := by
    rw [← he a default, ← gen_move X g.ok h, π.map_smul, List.map_singleton, he]
  have lat {a} (h : a ∈ latOne p S) : t a = 1 := ext fun b => by rw [← he b default, ht, ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.tr_lat X g.ok h]; rfl
  have kill : RankOneIdeal S χ ≤ Module.annihilator R M := Ideal.span_le.2 <| by
    rintro _ ⟨u, h, rfl⟩
    obtain ⟨γ, rfl⟩ := Matrix.GeneralLinearGroup.det_surjective (n := Fin 1) u
    have := ext (f := (χ (part S (princ γ.det)) : R) • 1) (f' := 1) fun a => mv (by rwa [mul_comm _ a, inv_mul_cancel_left, ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.mem_latOne X g.ok.lev, X.cls_emb])
    exact Module.mem_annihilator.2 fun z => by rw [sub_smul, one_smul, sub_eq_zero]; exact congr($this z)
  obtain ⟨w, hw⟩ : ∃ w : GA K 1 →* Rˣ, ∀ a, w a = ψ (part Sᶜ (X.cls a)) := ⟨(ψ.comp (part Sᶜ)).comp X.cls, fun _ => rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Pic X S →* Module.End R M, ∀ a : GA K 1, ρ a = (w a : R) • t a := by
    refine ⟨QuotientGroup.lift _ ⟨⟨fun a => (w a : R) • t a, by rw [w.map_one, lat (one_mem _), Units.val_one, one_smul]⟩, fun a b => ext fun c => ?_⟩
      (sup_le (fun a h => (?_ : (w a : R) • t a = 1)) fun a h => (?_ : (w a : R) • t a = 1)), fun _ => rfl⟩
    · simp only [smul_mul_smul_comm, w.map_mul, Units.val_mul, LinearMap.smul_apply, Module.End.mul_apply, te, mul_inv, mul_assoc]
    · have := g.cls.unram 1 _ ((ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.mem_latOne X g.ok.lev).1 h)
      rw [one_mul, ψ.map_one] at this
      rw [hw, this, lat h, Units.val_one, one_smul]
    obtain ⟨γ, rfl⟩ := h
    refine ext fun a => ?_
    have := Module.mem_annihilator.1 (kill (g.eq (princ γ.det))) (e a)
    rw [sub_smul, sub_eq_zero] at this
    rw [LinearMap.smul_apply, te, ← mv (γ := γ) (b := a) (by rw [mul_inv_cancel_left, inv_mul_cancel]; exact one_mem _), this, hw, X.cls_emb, smul_smul, mul_comm, ← Units.val_mul,
      ← ψ.map_mul, part_mul_compl, ← one_mul (princ _), g.cls.princ, ψ.map_one, Units.val_one, one_smul, Module.End.one_apply]
  have tρ (a) : t a = (w a⁻¹ : R) • ρ a := by rw [hρ, w.map_inv, smul_smul, Units.inv_mul, one_smul]
  have sh {v} (hv : v ∉ S) : t (KatzOperator.shift v) = (ψ (unif v) : R) • ρ (KatzOperator.shift v) := by rw [tρ, hw, cls_shift X g.ok.lev hv]
  refine ⟨kill, ρ, e 1, fun z => Submodule.span_le.2 (Set.range_subset_iff.2 fun a => ?_) (sp z), fun v h => by rw [hU v h, sh h]⟩
  rw [← mul_one a, ← inv_inv a, ← te, tρ]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem isRep_one (g : IsGlob p S χ ψ) {Ψ : OrdinaryCoefficientSystem 1 K R R} (h : IsDifferentialGraded R Ψ.Ch) (e : Ψ = X.one S χ) (U : Pl K → (h.cx ⟶ h.cx))
    (hU : ∀ v ∉ S, U v = h.toHom h (Cx.hecke v 1 Ψ)) : IsRep X S χ ψ fun v => H₀ (U v) := by
  subst e
  have := @Fintype.ofFinite _ (finite_pic X S)
  refine (exists_quot h (Quotient.out : Pic X S → _) (gen X S χ · [default]) (Pat.RankOne₂.exists_sum X g.ok h)).elim fun π k => ?_
  refine isRep_of X g π k.1 _ (fun a => (k.2.2 _ (isHom_tr X g.ok a)).1) k.2.1 _ fun v hv => (congrArg H₀ (hU v hv)).trans ((k.2.2 _ (isHom_tr X g.ok _)).2 _ fun x => ?_)
  rw [hecke_eq X g.ok hv, if_neg one_ne_zero, if_pos rfl, LinearMap.neg_apply, KatzOperator.shift]

theorem isRep (g : IsGlob p S (δ 0) ψ) : IsRep X S (δ 0) ψ fun v => act X S δ (Oper.hecke X S v 1) :=
  isRep_one X g (Pat.isDG_ordinaryChains X S δ ∅) (Pat.RankOne₂.ord_one X S δ ∅) (fun v => (Oper.hecke X S v 1).on (X.principalSeriesAt R S δ) ∅) fun _ hv => Sh.StageRingComparison.hecke_on δ g.ok.lev (Lw.supp_empty X) hv 1

theorem exists_cut : ∃ (n : ℕ) (J : Type) (_ : Finite J) (l : List J) (u : J → Pl K), ¬ p ∣ n ∧ (∀ j, u j ∉ wild p K) ∧
    ∀ (R : Type) [CommRing R] [Nontrivial R] [Algebra ℤ_[p] R] (S) (δ : Fin 1 → (Af K)ˣ →* Rˣ) ψ (r : R), IsGlob p S (δ 0) ψ → r * n = 1 → (∀ j, u j ∉ S) →
      IsCut S (fun v => act X S δ (Oper.hecke X S v 1)) (fun v => ψ (unif v))
        (act X S δ (word n (algebraMap R _ r) (fun j => algebraMap R _ (-((ψ (unif (u j)))⁻¹).1) * Oper.hecke X S (u j) 1) l)) := by
  have := finite_pic X (wild p K)
  obtain ⟨e, n, nd, eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := Pic X (wild p K))).ne' p hp.out.ne_one
  obtain ⟨_, V, -, out, all⟩ := Lw.exists_primes X
  refine ⟨n, {v // v ∈ V}, V.finite_toSet, V.attach, Subtype.val, nd, fun j => out _ j.2, fun R _ _ _ S δ ψ r g one out => ?_⟩
  obtain ⟨-, ρ, z₀, sp, ht⟩ := isRep X g
  generalize act X S δ = f at *
  rw [map_word f]; simp only [map_mul f, f.commutes]
  refine isCut_word (G := Pic X S) (t := fun v => f (Oper.hecke X S v 1)) (w := fun v => ψ (unif v)) (sh := fun v => KatzOperator.shift v) ρ sp ht (fun _ => pic_ind X g.ok.lev) (QuotientGroup.forall_mk.2 fun c => ?_) one out fun v h => ?_
  · refine (Nat.Coprime.pow_left_bijective (G := Pic X S) (hp.out.coprime_pow_of_not_dvd (m := e) fun d =>
      g.ok.nil.not_isUnit (isUnit_of_dvd_unit (Nat.cast_dvd_cast d) (g.isUnit X)))).1 ?_
    dsimp only
    rw [one_pow, ← pow_mul', ← eq, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact Lw.sup_le_sup X g.ok.lev (Subgroup.pow_index_mem _ c)
  · obtain ⟨w, m, k⟩ := (all g.ok.lev).1 v h
    exact ⟨⟨w, m⟩, List.mem_attach .., QuotientGroup.eq.2 k⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.RankOneLetters
