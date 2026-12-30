import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InnerPoints.InvariantTraces
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.DetectingPrimes
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UniformAuxiliaryPrimes
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA Filter IsLocalRing

theorem exists_kill (R E : Type) [CommRing R] [IsLocalRing R] [AddCommGroup E] [Module R E] [Finite E] :
    ∃ k : ℕ, ∀ r ∈ maximalIdeal R ^ k, ∀ e : E, r • e = 0 := by
  let f : ℕ → Submodule R E := fun k => maximalIdeal R ^ k • ⊤
  obtain ⟨k, hk⟩ : ∃ k, f (k + 1) = f k := by
    by_contra! H
    exact not_injective_infinite_finite f (strictAnti_nat_of_succ_lt fun k =>
      lt_of_le_of_ne (Submodule.smul_mono_left (Ideal.pow_le_pow_right k.le_succ)) (H k)).injective
  have fg : (f k).FG := ⟨(Set.toFinite (f k : Set E)).toFinset, by simp⟩
  have : f k = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) (f k) fg
    (le_of_eq (by simp only [f] at hk ⊢; rw [← Submodule.smul_assoc, smul_eq_mul, ← pow_succ', hk]))
    (maximalIdeal_le_jacobson ⊥)
  exact ⟨k, fun r hr e => (Submodule.mem_bot R).1 (this ▸ Submodule.smul_mem_smul hr Submodule.mem_top)⟩

theorem finite_residue (R E : Type) [CommRing R] [IsLocalRing R] [AddCommGroup E] [Module R E] [Finite E] {e : E} (he : e ≠ 0) :
    Finite (R ⧸ maximalIdeal R) := by
  let f := LinearMap.toSpanSingleton R E e
  have : Finite (R ⧸ LinearMap.ker f) := Finite.of_equiv _ f.quotKerEquivRange.symm.toEquiv
  have le : (LinearMap.ker f : Ideal R) ≤ maximalIdeal R := le_maximalIdeal fun h => he (by
    have : (1 : R) ∈ (LinearMap.ker f : Ideal R) := h ▸ Submodule.mem_top
    simpa [f] using this)
  exact Finite.of_surjective _ (Ideal.Quotient.factor_surjective le)

section limit
variable {R M : Type} [CommRing R] [IsCNL R] [AddCommGroup M] [Module R M] [Module.Finite R M] [Finite (R ⧸ maximalIdeal R)]

theorem finite_level (k : ℕ) : Finite (M ⧸ (maximalIdeal R ^ k • ⊤ : Submodule R M)) := by
  have := Ideal.finite_quotient_pow (IsNoetherian.noetherian (maximalIdeal R)) k
  have : Module.Finite (R ⧸ maximalIdeal R ^ k) (M ⧸ (maximalIdeal R ^ k • ⊤ : Submodule R M)) :=
    Module.Finite.of_restrictScalars_finite R _ _
  exact Module.finite_of_finite (R ⧸ maximalIdeal R ^ k)

theorem exists_limit (x : ℕ → M) : ∃ L : M, ∀ k i : ℕ, ∃ j ≥ i, x j - L ∈ maximalIdeal R ^ k • (⊤ : Submodule R M) := by
  obtain ⟨r, π, hπ⟩ := Module.Finite.exists_fin' R M
  choose v hv using fun j => hπ (x j)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hq (k : ℕ) (i : Fin r) : ∃ a : R, ∀ᶠ j in (U : Filter ℕ), v j i - a ∈ maximalIdeal R ^ k := by
    have := Ideal.finite_quotient_pow (IsNoetherian.noetherian (maximalIdeal R)) k
    obtain ⟨c, hc⟩ := Ultrafilter.eq_pure_of_finite (U.map fun j => Ideal.Quotient.mk (maximalIdeal R ^ k) (v j i))
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨a, ?_⟩
    have h : {Ideal.Quotient.mk (maximalIdeal R ^ k) a} ∈ U.map fun j => Ideal.Quotient.mk (maximalIdeal R ^ k) (v j i) := by
      rw [hc]; exact Ultrafilter.mem_pure.2 rfl
    filter_upwards [Ultrafilter.mem_map.1 h] with j hj
    exact (Ideal.Quotient.eq).1 hj
  choose a ha using hq
  have cau (i : Fin r) {m n : ℕ} (hmn : m ≤ n) : a m i ≡ a n i [SMOD (maximalIdeal R ^ m • ⊤ : Submodule R R)] := by
    obtain ⟨j, h₁, h₂⟩ := ((ha m i).and (ha n i)).exists
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, show a m i - a n i = (v j i - a n i) - (v j i - a m i) by ring]
    exact Ideal.sub_mem _ (Ideal.pow_le_pow_right hmn h₂) h₁
  choose L hL using fun i => IsPrecomplete.prec (I := maximalIdeal R) inferInstance (f := fun k => a k i) (cau i)
  refine ⟨π L, fun k i => ?_⟩
  obtain ⟨j, hj, hij⟩ := ((eventually_all.2 (ha k)).and (Ultrafilter.of_le atTop (eventually_ge_atTop i))).exists
  refine ⟨j, hij, ?_⟩
  rw [← hv, ← map_sub, pi_eq_sum_univ (v j - L), map_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [map_smul]
  refine Submodule.smul_mem_smul ?_ Submodule.mem_top
  have h := hL l k
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
  rw [Pi.sub_apply, show v j l - L l = (v j l - a k l) + (a k l - L l) by ring]
  exact Ideal.add_mem _ (hj l) h
end limit

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {R₀ 𝔤 : Type} [CommRing R₀] [Algebra ℤ_[p] R₀] [AddCommGroup 𝔤] [Module R₀ 𝔤]

structure Coc (S : D.K.Lev) (Ad : Representation R₀ D.K.G 𝔤) : Type 1 where
  E : Type
  [grp : AddCommGroup E]
  [mod : Module R₀ E]
  [zp : Module ℤ_[p] E]
  [tower : IsScalarTower ℤ_[p] R₀ E]
  [fin : Finite E]
  y : D.K.G → 𝔤 →ₗ[R₀] E
  mul : ∀ g h a, y (g * h) a = y g a + (D.K.ε g : ℤ_[p]) • y h (Ad g⁻¹ a)
  cont : ∃ U : OpenNormalSubgroup (𝔾 p), ∀ g u : D.K.G, (u : 𝔾 p) ∈ U → y (g * u) = y g
  unr : ∀ w ∉ S.set, ∀ g : D.K.G, (g : 𝔾 p) ∈ w.I → y g = 0

attribute [instance] Coc.grp Coc.mod Coc.zp Coc.tower Coc.fin

variable {S : D.K.Lev} {Ad : Representation R₀ D.K.G 𝔤}

namespace Coc

def Kill [IsLocalRing R₀] (c : Coc S Ad) (k : ℕ) : Prop := ∀ r ∈ maximalIdeal R₀ ^ k, ∀ e : c.E, r • e = 0

theorem Kill.mono [IsLocalRing R₀] {c : Coc S Ad} {j k : ℕ} (h : c.Kill j) (le : j ≤ k) : c.Kill k :=
  fun r hr => h r (Ideal.pow_le_pow_right le hr)

theorem Kill.map [IsLocalRing R₀] {c : Coc S Ad} {k : ℕ} (h : c.Kill k) {M : Type} [AddCommGroup M] [Module R₀ M] (f : M →ₗ[R₀] c.E)
    {m : M} (hm : m ∈ maximalIdeal R₀ ^ k • (⊤ : Submodule R₀ M)) : f m = 0 :=
  Submodule.smul_induction_on hm (fun r hr x _ => by rw [map_smul]; exact h r hr _) fun x z hx hz => by rw [map_add, hx, hz, add_zero]

variable (c : Coc S Ad)

theorem y_one : c.y 1 = 0 := LinearMap.ext fun a => by simpa using c.mul 1 1 a

theorem loc : IsLocallyConstant c.y := by
  obtain ⟨U, hU⟩ := c.cont
  refine (IsLocallyConstant.iff_exists_open _).2 fun g => ⟨(fun x : D.K.G => ((g⁻¹ * x : D.K.G) : 𝔾 p)) ⁻¹' U,
    U.isOpen'.preimage (by fun_prop), by simp, fun x hx => ?_⟩
  simpa using hU g (g⁻¹ * x) hx

def into (P : Submodule R₀ c.E) : Subgroup D.K.G where
  carrier := {g | ∀ a, c.y g a ∈ P}
  one_mem' a := by simp [c.y_one]
  mul_mem' {g h} hg hh a := by
    rw [c.mul]; exact P.add_mem (hg a) (P.smul_of_tower_mem _ (hh _))
  inv_mem' {g} hg a := by
    have e := c.mul g⁻¹ g a
    rw [inv_mul_cancel, c.y_one, LinearMap.zero_apply, inv_inv] at e
    rw [eq_neg_of_add_eq_zero_left e.symm]
    exact P.neg_mem (P.smul_of_tower_mem _ (hg _))

theorem isClosed_into (P : Submodule R₀ c.E) : IsClosed (c.into P : Set D.K.G) :=
  ⟨c.loc {f | ∀ a, f a ∈ P}ᶜ⟩

variable (hAk : ∀ x : D.K.G, (x : 𝔾 p) ∈ EisensteinLadder.pKer S → Ad x = 1)
include hAk

theorem y_pKer {x : D.K.G} (hx : (x : 𝔾 p) ∈ EisensteinLadder.pKer S) : c.y x = 0 := by
  obtain ⟨r, hr⟩ := exists_kill ℤ_[p] c.E
  suffices H : ∀ i j : ℕ, i + j = r → ∀ x : D.K.G, (x : 𝔾 p) ∈ EisensteinLadder.pKer S → ∀ a, (p : ℤ_[p]) ^ j • c.y x a = 0 from
    LinearMap.ext fun a => by simpa using H r 0 (by simp) x hx a
  intro i
  induction i with
  | zero =>
    intro j e x _ a
    obtain rfl : j = r := by omega
    exact hr _ (Ideal.pow_mem_pow (PadicInt.p_nonunit (p := p)) j) _
  | succ i ih =>
    intro j e x hx a
    let P : Submodule R₀ c.E := LinearMap.ker (algebraMap ℤ_[p] R₀ ((p : ℤ_[p]) ^ j) • LinearMap.id)
    have hP (z : c.E) : z ∈ P ↔ (p : ℤ_[p]) ^ j • z = 0 := by
      simp only [P, LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply, algebraMap_smul]
    refine (hP _).1 (Sh.RegularPoints.mem_of_pKer (S := S) (H := c.into P) (c.isClosed_into P)
      (fun g ⟨w, hw, hg⟩ a => by rw [c.unr w hw g hg]; exact P.zero_mem) (fun z hz a => (hP _).2 ?_) hx a)
    have pw : ∀ m : ℕ, c.y (z ^ m) a = m • c.y z a := fun m => by
      induction m with
      | zero => simp [c.y_one]
      | succ m im =>
        have ε : D.K.ε (z ^ m) = 1 := by rw [map_pow, InnerPoints.eps_pKer S hz, one_pow]
        have A1 : Ad (z ^ m)⁻¹ = 1 := hAk _ (inv_mem (pow_mem hz m))
        rw [pow_succ, c.mul, im, ε, A1, Units.val_one, one_smul, succ_nsmul]; rfl
    rw [pw, ← Nat.cast_smul_eq_nsmul ℤ_[p], smul_smul, ← pow_succ]
    exact ih (j + 1) (by omega) z hz a

theorem mul_pKer (g : D.K.G) {x : D.K.G} (hx : (x : 𝔾 p) ∈ EisensteinLadder.pKer S) : c.y (g * x) = c.y g :=
  LinearMap.ext fun a => by simp [c.mul, c.y_pKer hAk hx]

omit hAk in
theorem y_conj (h t : D.K.G) (ht : D.K.ε t = 1) {a : 𝔤} (ha : Ad t a = a) :
    c.y (h * t * h⁻¹) (Ad h a) = (D.K.ε h : ℤ_[p]) • c.y t a := by
  have e₁ : Ad h⁻¹ (Ad h a) = a := by simp [← Module.End.mul_apply, ← map_mul]
  have e₂ : Ad t⁻¹ a = a := by conv_lhs => rw [← ha]
                               simp [← Module.End.mul_apply, ← map_mul]
  have k := c.mul h h⁻¹ (Ad h a)
  rw [mul_inv_cancel, c.y_one, LinearMap.zero_apply, e₁] at k
  rw [mul_assoc, c.mul, c.mul, e₁, e₂, ht, Units.val_one, one_smul, smul_add, add_left_comm, ← k, add_zero]

end Coc

def Coc.pi {ι : Type} [Finite ι] (f : ι → Coc S Ad) : Coc S Ad where
  E := ∀ i, (f i).E
  y g := LinearMap.pi fun i => (f i).y g
  mul g h a := funext fun i => (f i).mul g h a
  cont := by
    choose U hU using fun i => (f i).cont
    have : IsOpen (⋂ i, (U i : Set (𝔾 p))) := isOpen_iInter_of_finite fun i => (U i).isOpen'
    obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one this (Set.mem_iInter.2 fun i => one_mem _)
    exact ⟨V, fun g u hu => LinearMap.ext fun a => funext fun i =>
      LinearMap.congr_fun (hU i g u (Set.mem_iInter.1 (hV hu) i)) a⟩
  unr w hw g hg := LinearMap.ext fun a => funext fun i => by simp [(f i).unr w hw g hg]

section detect
variable {r : ℕ} (s : Fin r → D.K.G)

def Coc.Φ (c : Coc S Ad) : (Fin r → 𝔤) →ₗ[R₀] c.E := ∑ i, (c.y (s i)).comp (LinearMap.proj i)

theorem Coc.Φ_pi {ι : Type} [Finite ι] (f : ι → Coc S Ad) (m : Fin r → 𝔤) (i : ι) : (Coc.pi f).Φ s m i = (f i).Φ s m := by
  simp only [Coc.Φ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  exact Finset.sum_apply i Finset.univ fun j => (Coc.pi f).y (s j) (m j)

variable (hAk : ∀ x : D.K.G, (x : 𝔾 p) ∈ EisensteinLadder.pKer S → Ad x = 1) (gen : Rep.Gens p (Set.range s ∪ inertiaOff D.K.G S.set))
include hAk gen

theorem Coc.mem_range (c : Coc S Ad) (g : D.K.G) (a : 𝔤) : ∃ m, c.Φ s m = c.y g a := by
  refine InnerPoints.mem_of_gens S gen (c.into (LinearMap.range (c.Φ s))) (c.isClosed_into _) (Set.union_subset ?_ ?_)
    (fun g hg a => by rw [c.y_pKer hAk hg]; exact Submodule.zero_mem _) g a
  · rintro _ ⟨i, rfl⟩ a
    exact ⟨Pi.single i a, by simp [Coc.Φ, Pi.single_apply, apply_ite]⟩
  · rintro g ⟨w, hw, hg⟩ a
    rw [c.unr w hw g hg]; exact Submodule.zero_mem _

variable [IsCNL R₀] [Module.Finite R₀ 𝔤] [Finite (R₀ ⧸ maximalIdeal R₀)]

theorem exists_level (k : ℕ) : ∃ W : Coc S Ad, W.Kill k ∧ ∀ c : Coc S Ad, c.Kill k →
    (∀ m, W.Φ s m = 0 → c.Φ s m = 0) ∧ ∀ g g' a, W.y g a = W.y g' a → c.y g a = c.y g' a := by
  have := finite_level (R := R₀) (M := Fin r → 𝔤) k
  let Q := (Fin r → 𝔤) ⧸ (maximalIdeal R₀ ^ k • ⊤ : Submodule R₀ (Fin r → 𝔤))
  let B := {q : Q // ∃ c : Coc S Ad, c.Kill k ∧ c.Φ s q.out ≠ 0}
  choose f hf using fun q : B => q.2
  have hW : (Coc.pi f).Kill k := fun x hx e => funext fun i => (hf i).1 x hx (e i)
  have main (c : Coc S Ad) (hc : c.Kill k) (m : Fin r → 𝔤) (hm : (Coc.pi f).Φ s m = 0) : c.Φ s m = 0 := by
    by_contra ne
    let q : Q := Submodule.Quotient.mk m
    have d : q.out - m ∈ maximalIdeal R₀ ^ k • (⊤ : Submodule R₀ (Fin r → 𝔤)) :=
      (Submodule.Quotient.eq _).1 (Quotient.out_eq q)
    have e {c : Coc S Ad} (hc : c.Kill k) : c.Φ s q.out = c.Φ s m := sub_eq_zero.1 (by rw [← map_sub]; exact hc.map _ d)
    refine (hf ⟨q, c, hc, by rwa [e hc]⟩).2 ?_
    show (f ⟨q, _⟩).Φ s q.out = 0
    rw [e (hf _).1, ← Coc.Φ_pi s f, hm]; rfl
  refine ⟨Coc.pi f, hW, fun c hc => ⟨main c hc, fun g g' a e => ?_⟩⟩
  let P := Coc.pi fun b : Bool => if b then c else Coc.pi f
  obtain ⟨m, hm⟩ := P.mem_range s hAk gen g a
  obtain ⟨m', hm'⟩ := P.mem_range s hAk gen g' a
  have h (b : Bool) : (if b then c else Coc.pi f).Φ s m = (if b then c else Coc.pi f).y g a :=
    (Coc.Φ_pi s _ m b).symm.trans (congrFun hm b)
  have h' (b : Bool) : (if b then c else Coc.pi f).Φ s m' = (if b then c else Coc.pi f).y g' a :=
    (Coc.Φ_pi s _ m' b).symm.trans (congrFun hm' b)
  have h₀ : (Coc.pi f).Φ s m = (Coc.pi f).y g a := h false
  have h₀' : (Coc.pi f).Φ s m' = (Coc.pi f).y g' a := h' false
  have h₁ : c.Φ s m = c.y g a := h true
  have h₁' : c.Φ s m' = c.y g' a := h' true
  have z := main c hc (m - m') (by rw [map_sub, h₀, h₀']; exact sub_eq_zero.2 e)
  rw [map_sub, h₁, h₁'] at z
  exact sub_eq_zero.1 z

theorem exists_vector (g : D.K.G) (a : 𝔤) : ∃ m, ∀ c : Coc S Ad, c.Φ s m = c.y g a := by
  choose W hW hd using exists_level (S := S) (Ad := Ad) s hAk gen
  choose x hx using fun k => (W k).mem_range s hAk gen g a
  have hx' {k : ℕ} (c : Coc S Ad) (hc : c.Kill k) : c.Φ s (x k) = c.y g a := by
    let P := Coc.pi fun b : Bool => if b then c else W k
    obtain ⟨m, hm⟩ := P.mem_range s hAk gen g a
    have h (b : Bool) : (if b then c else W k).Φ s m = (if b then c else W k).y g a :=
      (Coc.Φ_pi s _ m b).symm.trans (congrFun hm b)
    have h₀ : (W k).Φ s m = (W k).y g a := h false
    have h₁ : c.Φ s m = c.y g a := h true
    have z := (hd k c hc).1 (x k - m) (by rw [map_sub, hx k, h₀]; exact sub_self _)
    rw [map_sub, h₁] at z
    exact sub_eq_zero.1 z
  obtain ⟨L, hL⟩ := exists_limit (R := R₀) x
  refine ⟨L, fun c => ?_⟩
  obtain ⟨k, hk⟩ := exists_kill R₀ c.E
  obtain ⟨j, hj, hd'⟩ := hL k k
  rw [← hx' c (Coc.Kill.mono hk hj)]
  exact (sub_eq_zero.1 (by rw [← map_sub]; exact Coc.Kill.map hk _ hd')).symm

omit hAk gen in
theorem exists_index (k : ℕ) : ∃ j, ∀ m, (∀ c : Coc S Ad, c.Kill j → c.Φ s m = 0) →
    ∃ n, (∀ c : Coc S Ad, c.Φ s n = 0) ∧ m - n ∈ maximalIdeal R₀ ^ k • (⊤ : Submodule R₀ (Fin r → 𝔤)) := by
  by_contra! H
  choose x hx hne using H
  obtain ⟨L, hL⟩ := exists_limit (R := R₀) x
  have hL0 (c : Coc S Ad) : c.Φ s L = 0 := by
    obtain ⟨i, hi⟩ := exists_kill R₀ c.E
    obtain ⟨j, hj, d⟩ := hL i i
    rw [← sub_eq_zero.1 (show c.Φ s (x j) - c.Φ s L = 0 by rw [← map_sub]; exact Coc.Kill.map hi _ d)]
    exact hx j c (Coc.Kill.mono hi hj)
  obtain ⟨j, -, d⟩ := hL k 0
  exact hne j L hL0 d

end detect

variable {A : D.Cls}

theorem detect [IsCNL R₀] [Module.Finite R₀ 𝔤]
    (S₀ : A.Level) (Ad : Representation R₀ D.K.G 𝔤) (hAk : ∀ x : D.K.G, (x : 𝔾 p) ∈ EisensteinLadder.pKer S₀.1 → Ad x = 1)
    (R : Set D.K.G) (hRo : IsOpen R) (hRc : ∀ g ∈ R, ∀ h, h * g * h⁻¹ ∈ R)
    (hRk : ∀ g ∈ R, ∀ x : D.K.G, (x : 𝔾 p) ∈ EisensteinLadder.pKer S₀.1 → g * x ∈ R)
    (W : D.K.G → Submodule R₀ 𝔤) (hWi : ∀ g ∈ R, D.K.ε g = 1 → ∀ a ∈ W g, Ad g a = a)
    (hWc : ∀ g ∈ R, ∀ h, W (h * g * h⁻¹) = (W g).map (Ad h))
    (hWl : ∀ k : ℕ, ∃ U : OpenNormalSubgroup (𝔾 p), ∀ g ∈ R, ∀ u : D.K.G, (u : 𝔾 p) ∈ U →
      W (g * u) ⊔ (maximalIdeal R₀ ^ k) • (⊤ : Submodule R₀ 𝔤) = W g ⊔ (maximalIdeal R₀ ^ k) • (⊤ : Submodule R₀ 𝔤))
    (hWk : ∀ g ∈ R, ∀ x : D.K.G, (x : 𝔾 p) ∈ EisensteinLadder.pKer S₀.1 → W (g * x) = W g) :
    ∀ᶠ T in far A, ∀ c : Coc S₀.1 Ad,
      (∀ w ∈ T.primes \ S₀.1.primes, frob w ∈ R → ∀ a ∈ W (frob w), c.y (frob w) a = 0) →
      ∀ g ∈ R, D.K.ε g = 1 → ∀ a ∈ W g, c.y g a = 0 := by
  by_cases fin : Finite (R₀ ⧸ maximalIdeal R₀)
  swap
  · exact .of_forall fun T c _ g _ _ a _ => by_contra fun ne => fin (finite_residue R₀ c.E ne)
  obtain ⟨G₀, hG₀, gen⟩ := Rep.gens_lev S₀.1
  obtain ⟨r, s, rfl⟩ : ∃ (r : ℕ) (s : Fin r → D.K.G), Set.range s = G₀ := by
    obtain ⟨e⟩ := nonempty_fintype G₀
    exact ⟨Fintype.card G₀, Subtype.val ∘ (Fintype.equivFin G₀).symm, by simp [Set.range_comp]⟩
  choose mm hmm using exists_vector (Ad := Ad) s hAk gen
  let X : Set (Fin r → 𝔤) := {m | ∃ g ∈ R, D.K.ε g = 1 ∧ ∃ a ∈ W g, mm g a = m}
  let N : Submodule R₀ (Fin r → 𝔤) := ⨅ c : Coc S₀.1 Ad, LinearMap.ker (c.Φ s)
  let T' := Submodule.span R₀ X ⊔ N
  have noeth : IsNoetherian R₀ (Fin r → 𝔤) := inferInstance
  obtain ⟨F, hFX, hF⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R₀) X).1 (noeth.noetherian _)
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul (maximalIdeal R₀) T'
  obtain ⟨j, hj⟩ := exists_index (S := S₀.1) (Ad := Ad) s (k + 1)
  obtain ⟨Wj, -, hWj⟩ := exists_level (Ad := Ad) s hAk gen j
  obtain ⟨U₁, hU₁⟩ := Wj.cont
  obtain ⟨U₂, hU₂⟩ := hWl j
  choose g hgR hgε a haW hga using fun m : F => hFX m.2
  let O (m : F) : Set D.K.G := {x | ∃ h z : D.K.G, (z : 𝔾 p) ∈ EisensteinLadder.pKer S₀.1 ∧ h * x * z * h⁻¹ ∈ R ∧
    (((g m)⁻¹ * (h * x * z * h⁻¹) : D.K.G) : 𝔾 p) ∈ (U₁ : Set (𝔾 p)) ∩ U₂}
  have hOo (m : F) : IsOpen (O m) := by
    simp only [O, Set.ofPred_exists]
    refine isOpen_iUnion fun h => isOpen_iUnion fun z => ?_
    by_cases hz : (z : 𝔾 p) ∈ EisensteinLadder.pKer S₀.1
    · simp only [hz, true_and]
      exact (hRo.preimage (f := fun x : D.K.G => h * x * z * h⁻¹) (by fun_prop)).inter
        ((U₁.isOpen'.inter U₂.isOpen').preimage (f := fun x : D.K.G => (((g m)⁻¹ * (h * x * z * h⁻¹) : D.K.G) : 𝔾 p)) (by fun_prop))
    · simp [hz]
  have hOc (m : F) : ∀ x ∈ O m, ∀ l, l * x * l⁻¹ ∈ O m := by
    rintro x ⟨h, z, hz, hx⟩ l
    refine ⟨h * l⁻¹, l * z * l⁻¹, EisensteinLadder.conj_mem_pKer l.2 hz, ?_⟩
    rwa [show h * l⁻¹ * (l * x * l⁻¹) * (l * z * l⁻¹) * (h * l⁻¹)⁻¹ = h * x * z * h⁻¹ by group]
  have hOk (m : F) : ∀ x ∈ O m, ∀ l : D.K.G, (l : 𝔾 p) ∈ EisensteinLadder.pKer S₀.1 → x * l ∈ O m := by
    rintro x ⟨h, z, hz, hx⟩ l hl
    refine ⟨h, l⁻¹ * z, mul_mem (inv_mem hl) hz, ?_⟩
    rwa [show h * (x * l) * (l⁻¹ * z) * h⁻¹ = h * x * z * h⁻¹ by group]
  have hOn (m : F) : ∃ x ∈ O m, D.K.ε x = 1 := ⟨g m, ⟨1, 1, one_mem _, by simp [hgR m, one_mem]⟩, hgε m⟩
  choose v hvA hvS hvO hvT using fun m => far_frob (A := A) S₀.1 (hOo m) (hOc m) (hOk m) (hOn m)
  refine (eventually_all.2 hvT).mono fun T hT c hc g' hg' hε a' ha' => ?_
  suffices H : T' ≤ LinearMap.ker (c.Φ s) by
    rw [← hmm]; exact H (Submodule.mem_sup_left (Submodule.subset_span ⟨g', hg', hε, a', ha', rfl⟩))
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian T') (maximalIdeal_le_jacobson ⊥)
    (sup_le (hF ▸ Submodule.span_le.2 fun m hm => ?_) (le_sup_of_le_left (iInf_le _ c)))
  lift m to F using hm
  obtain ⟨h, z, hz, hbR, hb₁, hb₂⟩ := hvO m
  have εv : D.K.ε (frob (v m)) = 1 := (A.split _ (hvA m) (frob_mem (v m))).2
  have hxR : frob (v m) ∈ R := by
    have := hRk _ (hRc _ hbR h⁻¹) z⁻¹ (inv_mem hz)
    rwa [show h⁻¹ * (h * frob (v m) * z * h⁻¹) * h⁻¹⁻¹ * z⁻¹ = frob (v m) by group] at this
  have εz : D.K.ε z = 1 := InnerPoints.eps_pKer S₀.1 hz
  have εb : D.K.ε (h * frob (v m) * z * h⁻¹) = 1 := by simp [εv, εz]
  obtain ⟨b, hb⟩ : ∃ b, b = h * frob (v m) * z * h⁻¹ := ⟨_, rfl⟩
  rw [← hb] at hbR hb₁ hb₂ εb
  obtain ⟨a₁, ha₁, r₁, hr₁, e₁⟩ := Submodule.mem_sup.1
    ((hU₂ _ (hgR m) _ hb₂).ge (Submodule.mem_sup_left (haW m)))
  rw [mul_inv_cancel_left] at ha₁
  have kill : c.y b a₁ = 0 := by
    have hb' : b = h * (frob (v m) * z) * h⁻¹ := by rw [hb]; group
    rw [hb', hWc _ (hRk _ hxR z hz) h, hWk _ hxR z hz] at ha₁
    obtain ⟨a₂, ha₂, rfl⟩ := ha₁
    rw [hb', c.y_conj h _ (by simp [εv, εz]) (hWi _ (hRk _ hxR z hz) (by simp [εv, εz]) a₂ (by rw [hWk _ hxR z hz]; exact ha₂)),
      c.mul_pKer hAk _ hz, hc _ (Finset.mem_sdiff.2 ⟨hT m, hvS m⟩) hxR a₂ ha₂, smul_zero]
  have near (c' : Coc S₀.1 Ad) (h' : c'.Kill j) : c'.Φ s ((m : Fin r → 𝔤) - mm b a₁) = 0 := by
    rw [map_sub, ← hga m, hmm, hmm, sub_eq_zero, ← e₁, map_add, h'.map (c'.y (g m)) hr₁, add_zero]
    refine ((hWj c' h').2 b (g m) a₁ (LinearMap.congr_fun ?_ a₁)).symm
    simpa using hU₁ (g m) _ hb₁
  obtain ⟨n, hn, hd⟩ := hj _ near
  have hX : mm b a₁ ∈ Submodule.span R₀ X := Submodule.subset_span ⟨b, hbR, εb, a₁, ha₁, rfl⟩
  have hN : n ∈ N := (Submodule.mem_iInf _).2 hn
  have hm : (m : Fin r → 𝔤) ∈ T' := Submodule.mem_sup_left (Submodule.subset_span (hFX m.2))
  have hq := (hk (k + 1) (Nat.le_succ k)).le ⟨hd, T'.sub_mem (T'.sub_mem hm (Submodule.mem_sup_left hX)) (Submodule.mem_sup_right hN)⟩
  rw [Nat.add_sub_cancel_left, pow_one] at hq
  refine Submodule.mem_sup.2 ⟨mm b a₁ + n, add_mem ?_ (hn c), _, Submodule.smul_mono le_rfl inf_le_right hq, by abel⟩
  exact (hmm b a₁ c).trans kill

end ArtinAllFieldsProofs.UniformAuxiliaryPrimes
