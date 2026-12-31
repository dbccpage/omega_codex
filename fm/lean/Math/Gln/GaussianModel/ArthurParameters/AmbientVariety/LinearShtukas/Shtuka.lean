import Gln.GaussianModel.ArthurParameters.AmbientVariety.LinearShtukas.FormsOnPairs

noncomputable section

namespace ArthurParameters.Ground

open RamanujanBound Ambient Matrix
open scoped MatrixGroups

variable {𝔊 : Ground} {n R S T : Type} [Fintype n] [DecidableEq n] [CommRing R] [Algebra 𝔊.k R] [CommRing S] [Algebra 𝔊.k S] [CommRing T] [Algebra 𝔊.k T]
  {w D e e' : ℕ} {J : Ideal R} {J' : Ideal S} {Γ : Subgroup SL(𝔊.N n, 𝔊.F₀.K)}

instance : Module.Finite 𝔊.F₀.O 𝔊.F.O := .of_basis 𝔊.ramified.basis
instance : Module.Free 𝔊.F₀.O 𝔊.F.O := .of_basis 𝔊.ramified.basis

variable (𝔊) in
def basisK : Module.Basis (Fin 𝔊.r) 𝔊.F₀.K 𝔊.F.K := 𝔊.ramified.basis.localizationLocalization 𝔊.F₀.K (nonZeroDivisors 𝔊.F₀.O) 𝔊.F.K

def toK : GL n 𝔊.F.K →* GL (Fin (𝔊.N n)) 𝔊.F₀.K := Units.map (flat 𝔊.basisK).toMonoidHom

theorem coe_toK (γ : GL n 𝔊.F.K) : (toK γ).1 = flat 𝔊.basisK γ.1 := rfl

theorem flat_integral (M : Matrix n n 𝔊.F.O) : (flat 𝔊.ramified.basis M).map (algebraMap _ _) = flat 𝔊.basisK (M.map (algebraMap _ _)) :=
  flat_map _ M _ _ _ (by simp [← IsScalarTower.algebraMap_apply]) (by simp [basisK])

theorem diag_mul (e e' : n → ℕ) : 𝔊.diag R e * 𝔊.diag R e' = 𝔊.diag R fun a => e a + e' a := by simp [diag, pow_add]
theorem diag_comm (M : Matrix n n (𝔊.Δ R)) (w : ℕ) : M * 𝔊.diag R (fun _ => w) = 𝔊.diag R (fun _ => w) * M := by simp [diag_const]

theorem mul_shift_dvd {M : Matrix n n (𝔊.Δ R)} (h : M ∣ 𝔊.diag R fun _ => e) (l : e + e' ≤ w) : toW M * 𝔊.shift n R e' ∣ 𝔊.shift n R w := by
  obtain ⟨X, h⟩ := h
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [← map_mul]
  exact map_dvd _ ⟨X * 𝔊.diag R fun _ => c, by rw [← diag_mul, ← diag_mul, h, mul_assoc M, diag_comm X]; simp only [mul_assoc]⟩

theorem exists_multiple (γ : GL n 𝔊.F.K) (M : Matrix n n 𝔊.F.K) :
    ∃ (l : ℕ) (C : Matrix n n 𝔊.F.O), γ.1 * C.map (algebraMap _ 𝔊.F.K) = algebraMap _ 𝔊.F.O (𝔊.F₀.ϖ ^ l) • M := by
  obtain ⟨c, int⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors 𝔊.F.O) fun i : _ × _ => (γ⁻¹.1 * M) i.1 i.2
  obtain ⟨l, a⟩ := IsDiscreteValuationRing.associated_pow_irreducible (nonZeroDivisors.coe_ne_zero c) (irreducible_unif 𝔊.F.O)
  obtain ⟨b, h⟩ := a.dvd.trans (pow_dvd_pow_of_dvd ((dvd_pow_self _ (NeZero.ne 𝔊.r)).trans 𝔊.ramified.associated.dvd) l)
  choose C e using int
  refine ⟨l, .of fun i j => b * C (i, j), γ.eq_inv_mul_iff_mul_eq.1 ?_⟩
  rw [mul_smul_comm, map_pow, h, mul_comm c.1, mul_smul]; ext i j
  rw [map_apply, of_apply, map_mul, e, ← Algebra.smul_def]; rfl

theorem agree_of (π : R →ₐ[𝔊.k] S) [IsReduced S] (ker : RingHom.ker π ≤ J.radical) {δ γ γ' : GL n 𝔊.F.K} (m : ∃ ε ∈ Γ, ε.toGL = toK δ)
    {G G' U : Matrix n n (𝔊.Δ R)} (e : (δ * γ).1.map (algebraMap _ (𝔊.L S)) * (G.map (Δ.map π)).map (algebraMap _ (𝔊.L S)) =
      γ'.1.map (algebraMap _ (𝔊.L S)) * ((G' * U).map (Δ.map π)).map (algebraMap _ (𝔊.L S))) : Agree J Γ (toK γ) (toK γ') (toW G) (toW G') (toW U) := by
  obtain ⟨ε, m, k⟩ := m
  obtain ⟨l, C, h⟩ := exists_multiple γ' (δ * γ).1
  refine ⟨ε, m, l, flat 𝔊.ramified.basis C, ?_, ?_⟩
  · rw [flat_integral, coe_toK, ← map_mul, h, algebraMap_smul, AlgHom.map_smul_of_tower, ← coe_toK, map_mul, ← k]; rfl
  rw [toW_const, ← map_mul, ← map_mul, ← algebraMap_smul (𝔊.W R), ← _root_.map_smul, ← map_sub, ← algebraMap_smul (𝔊.Δ R), algebraMap_comm]
  generalize algebraMap _ 𝔊.F.O (𝔊.F₀.ϖ ^ l) = c at h
  suffices (C.map (algebraMap _ (𝔊.Δ R)) * G).map (Δ.map π) = (algebraMap _ (𝔊.Δ R) c • (G' * U)).map (Δ.map π) from
    tiny_toW fun a b => mem_ideal.2 fun i => ker (by
      rw [RingHom.mem_ker, ← Δ.digit_map, Matrix.sub_apply, map_sub]; exact congr(($(sub_eq_zero.2 congr($this a b))).digit i).trans (Δ.digit_zero i))
  refine Matrix.map_injective (𝔊.disc S).injective ((γ'.isUnit.map (algebraMap _ (𝔊.L S)).mapMatrix).mul_left_cancel ?_)
  rw [← algebraMap_smul 𝔊.F.K] at h
  replace h := congr(($h).map (algebraMap _ (𝔊.L S)))
  simp only [RingHom.mapMatrix_apply, Matrix.map_smul' _ _ _ (map_mul _), mul_smul_comm, ← e, algebraMap_field, Δ.map_const] at h ⊢
  rw [← smul_mul_assoc, ← h]; simp [Matrix.map_mul, Function.comp_def, algebraMap_field, mul_assoc]

variable (𝔊 n w D J) in
structure Linear where
  B : Matrix n n (𝔊.Δ R)
  right : Inclusion (Fin (𝔊.N n)) (𝔊.ι R)
  eq : right.b = toW B
  length : right.length = w * Fintype.card n
  dvd : B ∣ 𝔊.diag R fun _ => 2 * w
  γ : GL n 𝔊.F.K
  G : Matrix n n (𝔊.Δ R)
  index : ℕ
  det : Associated (𝔊.t R ^ index) G.det
  near : G ∣ 𝔊.diag R fun _ => D
  frob (a b) : (G.map Δ.σ * 𝔊.diag R (fun _ : n => w) - G * B) a b ∈ 𝔊.ideal J

namespace Linear

variable (f : 𝔊.Hom R S) (l : J ≤ J'.comap f.toRingHom) (x y : 𝔊.Linear n w D J)

@[simps] def map : 𝔊.Linear n w D J' where
  B := x.B.map f.disc
  right := x.right.map f.toRingHom f.comm
  eq := by rw [← map_toW, ← x.eq]
  length := x.length
  dvd := by simpa using map_dvd f.disc.mapMatrix x.dvd
  γ := x.γ
  G := x.G.map f.disc
  index := x.index
  det := by simpa [RingHom.map_det] using x.det.map f.disc
  near := by simpa using map_dvd f.disc.mapMatrix x.near
  frob a b := by simpa [diag_const, mul_apply, f.disc_σ] using f.mem_ideal (x.frob a b) l

theorem map_id : x.map (.of (.id _ _)) le_rfl = x := by simp [map, funext Δ.map_id]; rfl

theorem map_map {J'' : Ideal T} (g : 𝔊.Hom S T) (l' : J' ≤ J''.comap g.toRingHom) (h : 𝔊.Hom R T) (l'') (e : g.toRingHom.comp f.toRingHom = h.toRingHom) :
    (x.map f l).map g l' = x.map h l'' := by
  obtain ⟨_, c⟩ := h; subst e
  simp only [map, mk.injEq, true_and, and_true]
  exact ⟨Matrix.ext fun _ _ => Δ.ext (by simp), rfl, Matrix.ext fun _ _ => Δ.ext (by simp)⟩

theorem le_frob : J ≤ J.comap (𝔊.frob R).toRingHom := fun _ m => J.pow_mem_of_mem m _ (pow_pos 𝔊.F₀.p_pos _)

abbrev twist : 𝔊.Linear n w D J := x.map (𝔊.frob R) le_frob

@[simps] def pair : 𝔊.Pair n (4 * w + D) (w * Fintype.card n) J where
  left := 𝔊.power R fun _ => w
  right := x.right
  left_length := by simp [Inclusion.length, mul_comm]
  right_length := x.length
  left_dvd := dvd_of_mul_right_dvd (mul_shift_dvd (e' := 0) dvd_rfl (by omega))
  right_dvd := x.eq ▸ dvd_of_mul_right_dvd (mul_shift_dvd (e' := 0) x.dvd (by omega))
  γ := toK x.γ
  G := toW x.G
  index := x.index
  frob := by simpa [x.eq, Matrix.map_mul, σ_toW, diag] using tiny_toW x.frob
  det := det_toW x.det
  near := mul_shift_dvd x.near (by omega)

variable (Γ) in
structure Iso (U : GL n (𝔊.Δ R)) (u : R) : Prop where
  square : x.right.Square (toW U.1) y.right (toW (U.1.map Δ.σ)) u
  det : (top U.1 fun _ => w).det = 1
  agree : Agree J Γ (toK x.γ) (toK y.γ) (toW x.G) (toW y.G) (toW U.1)

variable {x y} {U : GL n (𝔊.Δ R)} {u : R}

theorem Iso.map (h : x.Iso Γ y U u) : (x.map f l).Iso Γ (y.map f l) (U.map f.disc) (f.toRingHom u) where
  square := by simpa [map_toW, Function.comp_def, f.disc_σ] using! h.square.map f.toRingHom f.comm
  det := by simpa only [RingHom.map_det, RingHom.mapMatrix_apply, map_top, map_one] using! congr(f.toRingHom $h.det)
  agree := by simpa only [map_toW] using! h.agree.map f l

theorem Iso.left (h : x.Iso Γ y U u) (le : w ≤ 𝔊.r) : (𝔊.power R fun _ => w).Square (toW U.1) (𝔊.power R fun _ => w) (toW U.1) 1 :=
  h.det ▸ square_power (fun _ => le) (diag_comm ..)

variable (w D e Γ) in
structure Section where
  val {R : Type} [CommRing R] [Algebra 𝔊.k R] {J : Ideal R} [IsAdicComplete J R] : 𝔊.Linear n w D J → R
  map {R S : Type} [CommRing R] [Algebra 𝔊.k R] {J : Ideal R} [IsAdicComplete J R] [CommRing S] [Algebra 𝔊.k S] {J' : Ideal S} [IsAdicComplete J' S]
    (a : R →ₐ[𝔊.k] S) (l : J ≤ J'.comap (Hom.of a).toRingHom) (x : 𝔊.Linear n w D J) : val (x.map (.of a) l) = a (val x)
  iso {R : Type} [CommRing R] [Algebra 𝔊.k R] {J : Ideal R} [IsAdicComplete J R] {x y : 𝔊.Linear n w D J} {U u} : x.Iso Γ y U u → val y = u ^ e * val x

def Section.mul (f : Section w D e Γ) (g : Section w D e' Γ) (i j : ℕ) {d : ℕ} (h : e * i + e' * j = d) : Section w D d Γ where
  val x := f.val x ^ i * g.val x ^ j
  map := by simp [f.map, g.map]
  iso I := by rw [f.iso I, g.iso I, ← h]; ring

def basic (E : Embedding (4 * w + D) (w * Fintype.card n) Γ) (i : Fin E.Φ.count) : Section w D E.Φ.deg Γ where
  val x := E.val x.pair i
  map a l x := by rw [← E.val_map _ a l]; congr 1; simp only [pair, Pair.map, map_toW, power_map]; rfl
  iso {_ _ _ _ _ x y U u} h := by
    simpa using (E.val_iso (x := x.pair) (y := y.pair) (U := Units.map toW.toMonoidHom U) (L := Units.map toW.toMonoidHom U) (v := u)
      (h.left (by have := E.le; omega)) (by have := h.square; rwa [← σ_toW] at this) h.agree i).symm

def Roots (_ : Ground) (R : Type) : Type := R

instance : CommRing (Roots 𝔊 R) := ‹_›
instance : Algebra 𝔊.k (Roots 𝔊 R) := RingHom.toAlgebra ((𝔊.frob R).toRingHom.comp (algebraMap _ _))

theorem Section.twist [c : IsAdicComplete J R] (f : Section w D e Γ) (h : x.twist.Iso Γ y.twist U u) : f.val y ^ 𝔊.q = u ^ e * f.val x ^ 𝔊.q := by
  let a : R →ₐ[𝔊.k] Roots 𝔊 R := ⟨(𝔊.frob R).toRingHom, fun _ => rfl⟩
  let b : 𝔊.Hom R (Roots 𝔊 R) := ⟨.id R, fun c => ((𝔊.frob R).comm c).symm⟩
  let I : Ideal (Roots 𝔊 R) := J
  have : IsAdicComplete I (Roots 𝔊 R) := c
  have l : J ≤ I.comap b.toRingHom := fun _ => id
  have := f.iso (h.map b l)
  simp only [map_map (𝔊.frob R) le_frob _ b l (.of a) (le_frob (𝔊 := 𝔊) (J := J)) rfl] at this
  rw [← frob_apply, ← frob_apply]; exact (f.map (J' := I) a _ y).symm.trans (this.trans (congrArg _ (f.map (J' := I) a _ x)))

end Linear

end ArthurParameters.Ground
