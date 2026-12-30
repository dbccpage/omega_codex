import Gln.GaussianModel.ArthurParameters.AmbientVariety.Display.GrothendieckMessing

noncomputable section
namespace ArthurParameters.Ambient.Setup.Display

open RamanujanBound Legs
open RamanujanBound.Witt Matrix Gauge
variable {𝔖 : Setup} {S S' P B : Type} [CommRing S] [Algebra 𝔖.k S] [CommRing S'] [Algebra 𝔖.k S'] [CommRing P] [Algebra 𝔖.k P]
  [CommRing B] [Algebra 𝔖.k B] [Algebra.FiniteType 𝔖.k S]

section
variable (x : 𝔖.Display B) (π : P →ₐ[𝔖.k] B) (sur : Function.Surjective π) (a : P →ₐ[𝔖.k] S) (h : ∀ f, π f = 0 → IsNilpotent (a f))

def nearPoint (s : S →ₐ[𝔖.k] 𝔖.k) : B →ₐ[𝔖.k] 𝔖.k := π.liftOfSurjective sur (s.comp a) fun f z => apply_nil s (h f z)

@[simp] theorem nearPoint_apply (s) (f : P) : nearPoint π sur a h s (π f) = s (a f) := AlgHom.liftOfSurjective_apply ..

theorem nearPoint_eq (s) (f : B) : s (a (Function.surjInv sur f)) = nearPoint π sur a h s f := by
  rw [← nearPoint_apply π sur a h, Function.surjInv_eq sur]

def nearVec {ι : 𝔖.F.𝔽 →+* B} (κ : 𝔖.F.𝔽 →+* S) (z : Witt ι) : Witt κ := ⟨fun i => a (Function.surjInv sur (z.coeff i))⟩

def nearUnit {ι : 𝔖.F.𝔽 →+* B} (κ : 𝔖.F.𝔽 →+* S) (U : GL (Fin 𝔖.N) (Witt ι)) : GL (Fin 𝔖.N) (Witt κ) :=
  .mk'' (U.1.map (nearVec π sur a κ)) <| Witt.isUnit_iff.2 <| isUnit_of_points fun s : S →ₐ[𝔖.k] 𝔖.k => by
    convert (((isUnits_det_units U).map res).map (nearPoint π sur a h s)).ne_zero using 1
    simp only [RingHom.map_det, AlgHom.map_det]; congr 1; ext; exact nearPoint_eq π sur a h ..

def near : 𝔖.Display S where
  U := nearUnit π sur a h _ x.U
  V := nearUnit π sur a h _ x.V
  g s := x.g (nearPoint π sur a h s)
  det_g _ := x.det_g _
  short s := by convert x.short (nearPoint π sur a h s) using 1; ext <;> exact nearPoint_eq π sur a h ..
  eq s := by
    have : (slope x.U.1 x.V.1).map (𝔖.map₀ (nearPoint π sur a h s)) =
        (slope (nearUnit π sur a h _ x.U).1 (nearUnit π sur a h _ x.V).1).map (𝔖.map₀ s) := by
      rw [map_slope, map_slope]; congr 1 <;> ext <;> exact (nearPoint_eq ..).symm
    exact (x.eq _).trans congr(_ * ($this).map (𝔖.val (.id _ _)))
  regular := by
    obtain ⟨n, G, e⟩ := x.regular
    refine ⟨n, G.map (nearVec π sur a _), fun s => .trans ?_ (e _)⟩
    ext1 i j; exact congrArg (algebraMap (𝔖.F.W 𝔖.k) _) (by ext; exact nearPoint_eq ..)

theorem map_near [Algebra.FiniteType 𝔖.k S'] (b : S →ₐ[𝔖.k] S') : (x.near π sur a h).map b = x.near π sur (b.comp a) fun f z => (h f z).map b :=
  Display.ext (Units.ext rfl) (Units.ext rfl) rfl

theorem near_comp (b : B →ₐ[𝔖.k] S) (h) : x.near π sur (b.comp π) h = x.map b := by
  refine Display.ext ?_ ?_ (funext fun s => congrArg x.g (AlgHom.ext (sur.forall.2 (nearPoint_apply π sur _ h s)))) <;>
    ext <;> exact congrArg b (Function.surjInv_eq sur _)
end

structure Ratio (x y : 𝔖.Display S) (e : ℕ) (u : 𝔖.W₀ S) (M : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (𝔖.W₀ S)) : Prop where
  den (s) : 𝔖.val s u = 𝔖.ϖL ^ e * (y.g s).det
  num (s) : y.g s * M.map (𝔖.val s) = 𝔖.val s u • x.g s

variable {x y : 𝔖.Display S} {e : ℕ} {u : 𝔖.W₀ S} {M : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (𝔖.W₀ S)}

theorem ratio {n n' : ℕ} {G G' : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (𝔖.W₀ S)} (h : ∀ s, G.map (𝔖.val s) = 𝔖.ϖL ^ n • x.g s)
    (h' : ∀ s, G'.map (𝔖.val s) = 𝔖.ϖL ^ n' • y.g s) (j : ℕ) :
    Ratio x y (j + n + n' * 𝔖.N) (ϖ _ ^ (j + n) * G'.det) (ϖ (𝔖.ι₀ S) ^ (j + n') • (G'.adjugate * G)) where
  den s := by simp [AlgHom.map_det, h']; ring
  num s := by
    have := congr((ϖ (𝔖.ι₀ S) ^ j • ($(G'.mul_adjugate) * G)).map (𝔖.val s))
    simpa only [smul_one_mul, Matrix.map_smul' _ _ _ (map_mul (𝔖.val s)), Matrix.map_mul, h, h', map_mul, map_pow, val_ϖ, mul_smul_comm, smul_mul_assoc,
      mul_assoc, one_mul, smul_smul, pow_add, mul_comm, mul_left_comm] using this

namespace Ratio
variable (r : Ratio x y e u M)
include r

theorem map (a : S →ₐ[𝔖.k] S') : Ratio (x.map a) (y.map a) e (𝔖.map₀ a u) (M.map (𝔖.map₀ a)) :=
  ⟨fun s => r.den (s.comp a), fun s => r.num (s.comp a)⟩

theorem point_eq (s) : ∃ c, IsUnit c ∧ 𝔖.point s u = ϖ _ ^ e * c :=
  (y.det_g s).imp fun c h => ⟨h.1, IsFractionRing.injective _ 𝔖.L (by rw [← val_apply, r.den, h.2, ϖL_eq]; simp)⟩

theorem dvd (s) : ϖ _ ^ e ∣ 𝔖.point s u := (r.point_eq s).imp fun _ => And.right

theorem exists_gauge [IsReduced S] (du : ϖ _ ^ e ∣ u) (dM : ∀ i j, ϖ _ ^ e ∣ M i j) (t : ∀ i : 𝔖.Cell, M i.1 i.2 ∈ tail _ (e + 1)) :
    ∃ h : 𝔖.Gauge S, y = h • x := by
  obtain ⟨c, rfl⟩ := du
  obtain ⟨H, rfl⟩ : ∃ H : Matrix (Fin 𝔖.N) (Fin 𝔖.N) _, M = ϖ (𝔖.ι₀ S) ^ e • H := by choose H h using dM; exact ⟨H, Matrix.ext h⟩
  lift c to (𝔖.W₀ S)ˣ using Witt.isUnit_iff.2 <| isUnit_of_points fun s : S →ₐ[𝔖.k] 𝔖.k => by
    obtain ⟨d, i, k⟩ := r.point_eq s
    rw [map_mul, map_pow, map_ϖ] at k
    obtain rfl := (isRegular_ϖ.pow e).left k
    exact (Witt.isUnit_iff.1 i).ne_zero
  refine (Display.exists_gauge (H := c⁻¹.1 • H) ?_ fun s => ?_).imp fun _ => And.right
  · have (i : 𝔖.Cell) : res (H i.1 i.2) = 0 := by simpa [coeff_ϖ_pow_mul, res_apply] using mem_tail.1 (t i) e e.lt_succ_self
    intro i a j b; simp [this (⟨i, by simpa using a⟩, ⟨j, by simpa using b⟩)]
  · have := r.num s
    simp only [Matrix.map_smul' _ _ _ (map_mul (𝔖.val s)), mul_smul_comm, map_mul, mul_smul, map_pow, val_ϖ] at this ⊢
    rw [smul_right_injective _ (pow_ne_zero e ϖL_ne_zero) this, smul_smul, ← map_mul, c.inv_mul, map_one, one_smul]

theorem point_num {s} {h : 𝔖.Gauge 𝔖.k} (k : y.map s = h • x.map s) (i j) : 𝔖.point s (M i j) = 𝔖.point s u * 𝔖.point (.id _ _) (lin₀ h i j) := by
  have g : x.g s = y.g s * (lin₀ h⁻¹⁻¹).1.map (𝔖.val (.id _ _)) := congr(($(eq_inv_smul_iff.2 k.symm)).g (.id _ _))
  have := r.num s
  rw [g, inv_inv, ← mul_smul_comm] at this
  exact IsFractionRing.injective _ 𝔖.L (by rw [map_mul]; exact congr($((y.isUnit_g s).mul_left_cancel this) i j))

end Ratio

theorem exists_cover (e : ∀ s : S →ₐ[𝔖.k] 𝔖.k, ∃ h : 𝔖.Gauge 𝔖.k, y.map s = h • x.map s) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra 𝔖.k T) (_ : Algebra.FiniteType 𝔖.k T) (a : S →ₐ[𝔖.k] T), a.toRingHom.FaithfullyFlat ∧
      ∃ v n, ∃ h : 𝔖.Gauge T, y.map a = h • (x.map a).shift v n := by
  obtain ⟨n, u, M, r⟩ : ∃ n u M, Ratio x y n u M := let ⟨_, _, h⟩ := x.regular; let ⟨_, _, h'⟩ := y.regular; ⟨_, _, _, ratio h h' 0⟩
  obtain ⟨T, _, _, _, a, flat, root⟩ := 𝔖.exists_roots S n
  let π := Ideal.Quotient.mkₐ 𝔖.k (nilradical T)
  have : IsReduced (T ⧸ nilradical T) := (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  replace root (f) : ∃ t, t ^ 𝔖.F.p ^ n = π.comp a f := let ⟨t, e⟩ := root f; ⟨π t, by simp [← e]⟩
  choose h e using e
  obtain ⟨g, k⟩ := (r.map (π.comp a)).exists_gauge (dvd_of_points _ root r.dvd)
    (fun i j => dvd_of_points _ root fun s => r.point_num (e s) i j ▸ (r.dvd s).mul_right _) fun i => mem_tail.2 fun j l =>
      ((nil_of_points (f := (M i.1 i.2).coeff j) fun s => mem_tail.1
        (r.point_num (e s) i.1 i.2 ▸ mul_mem_tail (mem_tail_of_dvd (r.dvd s)) (mem_tail_one.2 (by simp [res_lin₀ _ i.1.2 i.2.2]))) j l).map (π.comp a)).eq_zero
  obtain ⟨v, _, k⟩ := exists_shift (x := x.map a) (y := y.map a) π Ideal.Quotient.mk_surjective (fun _ => Ideal.Quotient.eq_zero_iff_mem.1) k
  exact ⟨T, _, _, ‹_›, a, flat, v, _, k⟩

open TensorProduct in
theorem exists_radicial [Algebra.FiniteType 𝔖.k B] (x : 𝔖.Display B)
    (inj : ∀ (s t : B →ₐ[𝔖.k] 𝔖.k) (h : 𝔖.Gauge 𝔖.k), x.map s = h • x.map t → s = t) :
    ∃ Q : ℕ, ∀ (S : Type) [CommRing S] [Algebra 𝔖.k S] [Algebra.FiniteType 𝔖.k S] (a b : B →ₐ[𝔖.k] S) (h : 𝔖.Gauge S),
      x.map a = h • x.map b → ∀ f, (a f - b f) ^ Q = 0 := by
  let R := B ⊗[𝔖.k] B
  have : Algebra.FiniteType 𝔖.k R := .trans ‹Algebra.FiniteType 𝔖.k B› inferInstance
  have := Algebra.FiniteType.isNoetherianRing 𝔖.k R
  let l : B →ₐ[𝔖.k] R := Algebra.TensorProduct.includeLeft
  let r : B →ₐ[𝔖.k] R := Algebra.TensorProduct.includeRight
  let J : Ideal R := ⨅ (S : Type) (_ : CommRing S) (_ : Algebra 𝔖.k S) (_ : Algebra.FiniteType 𝔖.k S) (c : R →ₐ[𝔖.k] S) (h : 𝔖.Gauge S)
    (_ : (x.map l).map c = h • (x.map r).map c), RingHom.ker c
  suffices key : ∀ s : R →ₐ[𝔖.k] 𝔖.k, (∀ g ∈ J, s g = 0) → ∃ h : 𝔖.Gauge 𝔖.k, (x.map l).map s = h • (x.map r).map s by
    obtain ⟨Q, le⟩ := J.exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
    refine ⟨Q, fun S _ _ _ a b h e f => ?_⟩
    have := le (Ideal.pow_mem_pow (mem_radical_of_points (f := l f - r f) fun s z =>
      let ⟨h, e⟩ := key s z; (map_sub ..).trans (sub_eq_zero.2 congr($(inj (s.comp l) (s.comp r) h e) f))) Q)
    simp only [J, Ideal.mem_iInf] at this
    obtain ⟨c, rfl, rfl⟩ : ∃ c : R →ₐ[𝔖.k] S, c.comp l = a ∧ c.comp r = b :=
      ⟨_, Algebra.TensorProduct.productMap_left a b, Algebra.TensorProduct.productMap_right a b⟩
    simpa using this S _ _ ‹_› c h e
  simp only [J, Ideal.mem_iInf]
  clear J
  generalize x.map l = y, x.map r = z
  obtain ⟨n, G, val, eq⟩ := z.exists_matrix
  obtain ⟨n', G', val', eq'⟩ := y.exists_matrix
  obtain ⟨j, nil⟩ := 𝔖.exists_exponent R
  have rat := ratio val val' j
  have tl : ϖ _ ^ (j + n) * G'.det ∈ tail _ (j + n + n' * 𝔖.N) := mem_tail.2 fun i lt => by
    have := nil_of_points (f := (ϖ _ ^ (j + n) * G'.det).coeff i) fun s => mem_tail.1 (mem_tail_of_dvd (rat.dvd s)) i lt
    rw [coeff_ϖ_pow_mul] at this ⊢
    split_ifs at this ⊢
    exacts [rfl, by simp [pow_add, pow_mul, nil _ this.of_pow]]
  intro s zero
  have key (a b : (Fin 𝔖.N)) (d : ℕ) (m : ∀ (S : Type) [CommRing S] [Algebra 𝔖.k S] (h : 𝔖.Gauge S), lin₀ h a b ∈ tail _ d) :
      𝔖.map₀ s ((ϖ (𝔖.ι₀ R) ^ (j + n') • (G'.adjugate * G)) a b) ∈ tail _ (j + n + n' * 𝔖.N + d) := mem_tail.2 fun i lt => by
    refine IsReduced.eq_zero _ ⟨𝔖.F.q, (map_pow s ..).symm.trans (zero _ fun S _ _ _ c h e => ?_)⟩
    have sm {T T' : Type} [CommRing T] [CommRing T'] {ι : 𝔖.F.𝔽 →+* T} {κ : 𝔖.F.𝔽 →+* T'} (f : Witt ι →ₐ[𝔖.F.O] Witt κ) (c) (M : Matrix (Fin 𝔖.N) (Fin 𝔖.N) _) :=
      Matrix.map_smul' f c M (map_mul f)
    have down {x : 𝔖.Display R} {G : Matrix (Fin 𝔖.N) (Fin 𝔖.N) _} (eq : ϖ (𝔖.ι₀ R) • G.map σ = G * slope x.U.1 x.V.1) :
        ϖ (𝔖.ι₀ S) • (G.map (𝔖.map₀ c)).map σ = G.map (𝔖.map₀ c) * slope (x.map c).U.1 (x.map c).V.1 := by
      have := congr(($eq).map (𝔖.map₀ c))
      rw [sm, map_ϖ, Matrix.map_mul, map_slope] at this
      exact .trans (congrArg _ (by ext; simp)) this
    have rig := rigid (U := (z.map c).U) (V := (z.map c).V)
      (G := ϖ (𝔖.ι₀ S) ^ n' • G.map (𝔖.map₀ c) - ϖ (𝔖.ι₀ S) ^ n • (G'.map (𝔖.map₀ c) * (lin₀ h).1)) (by
        simp only [Matrix.map_sub _ (map_sub σ), sm, map_pow, map_ϖ, smul_sub, smul_comm (ϖ (𝔖.ι₀ S)) (_ ^ _), Matrix.map_mul]
        rw [down eq, ← smul_mul_assoc (ϖ _), down eq', e, mul_assoc, slope_smul]; simp only [sub_mul, smul_mul_assoc, mul_assoc]) fun t => by
        have g : z.g (t.comp c) = y.g (t.comp c) * (lin₀ h⁻¹⁻¹).1.map (𝔖.val t) := congr(($(eq_inv_smul_iff.2 e.symm)).g t)
        simp [Matrix.map_sub, Matrix.map_smul' _ _ _ (map_mul (𝔖.val t)), Matrix.map_mul, Function.comp_def, val, val', g, smul_comm (𝔖.ϖL ^ n)]
    replace rig := congr((ϖ (𝔖.ι₀ S) ^ j • G'.adjugate.map (𝔖.map₀ c)).map σ * $rig)
    rw [← Matrix.map_mul, mul_zero, mul_sub, smul_mul_smul_comm, smul_mul_smul_comm, ← mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul, adjugate_mul,
      Matrix.map_sub _ (map_sub σ), sub_eq_zero, sm (𝔖.map₀ c)] at rig
    have : σ (𝔖.map₀ c ((ϖ (𝔖.ι₀ R) ^ (j + n') • (G'.adjugate * G)) a b)) = σ (𝔖.map₀ c (ϖ _ ^ (j + n) * G'.det) * lin₀ h a b) := by
      simpa [-Matrix.map_mul, pow_add, mul_assoc] using congr($rig a b)
    have := congr(($this).coeff i)
    rw [coeff_σ, coeff_σ, mem_tail.1 (mul_mem_tail (x := 𝔖.map₀ c _) (map_mem_tail _ tl) (m S h)) i lt, zero_pow 𝔖.F.one_lt_q.ne_bot] at this
    exact (map_pow ..).trans this
  have dvd {w : 𝔖.W₀ 𝔖.k} {e} : w ∈ tail _ e → ϖ _ ^ e ∣ w := pow_dvd_iff.2
  exact (rat.map s).exists_gauge (dvd (map_mem_tail _ tl)) (fun a b => dvd (key a b 0 (by simp [mem_tail]))) fun i => key _ _ 1 fun _ _ _ h => mem_tail_one.2 (res_lin₀ h i.1.2 i.2.2)

end ArthurParameters.Ambient.Setup.Display
