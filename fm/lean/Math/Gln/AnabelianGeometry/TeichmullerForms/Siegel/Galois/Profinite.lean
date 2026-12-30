import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.SymplecticForm
import Gln.AbelianVarieties.UniformBounds.Periods.CoherentResidues
import Gln.ZilberPink.Siegel.GaloisAction.MarkingsExistence

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.Galois
open Matrix Filter Topology

open AbelianUniformBounds (ProfiniteIntegerRing)

section congruence
variable {ι κ μ : Type} {R S : Type*} [CommRing R] [CommRing S] {M N : ℕ} {A B C : Matrix ι κ R}

def Congr (N : ℕ) (A B : Matrix ι κ R) : Prop := ∀ i j, (N : R) ∣ A i j - B i j

theorem Congr.refl (A : Matrix ι κ R) : Congr N A A := fun _ _ => by simp

theorem Congr.symm (h : Congr N A B) : Congr N B A := fun i j => dvd_sub_comm.1 (h i j)

theorem Congr.trans (h : Congr N A B) (h' : Congr N B C) : Congr N A C := fun i j => by
  simpa using (h i j).add (h' i j)

theorem Congr.of_dvd (h : Congr N A B) (d : M ∣ N) : Congr M A B := fun i j =>
  (Nat.cast_dvd_cast d).trans (h i j)

theorem Congr.transpose (h : Congr N A B) : Congr N Aᵀ Bᵀ := fun i j => h j i

theorem Congr.map (h : Congr N A B) (f : R →+* S) : Congr N (A.map f) (B.map f) := fun i j => by
  simpa using map_dvd f (h i j)

theorem Congr.mul [Fintype κ] {A' B' : Matrix κ μ R} (h : Congr N A B) (h' : Congr N A' B') :
    Congr N (A * A') (B * B') := fun i j => by
  rw [mul_apply, mul_apply, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun k _ => dvd_mul_sub_mul (h i k) (h' k j)

theorem Congr.smul {a b : R} (h : (N : R) ∣ a - b) (A : Matrix ι κ R) : Congr N (a • A) (b • A) :=
  fun _ _ => dvd_mul_sub_mul h (by simp)

variable (R) in
def ofInt (A : Matrix ι κ ℤ) : Matrix ι κ R := A.map Int.cast

@[simp] theorem ofInt_apply (A : Matrix ι κ ℤ) (i j) : ofInt R A i j = A i j := rfl

theorem ofInt_mul [Fintype κ] (A : Matrix ι κ ℤ) (B : Matrix κ μ ℤ) :
    ofInt R (A * B) = ofInt R A * ofInt R B := Matrix.map_mul (f := Int.castRingHom R)

@[simp] theorem ofInt_one [DecidableEq ι] : ofInt R (1 : Matrix ι ι ℤ) = 1 := by simp [ofInt]

theorem ofInt_transpose (A : Matrix ι κ ℤ) : ofInt R Aᵀ = (ofInt R A)ᵀ := rfl

theorem ofInt_smul (k : ℤ) (A : Matrix ι κ ℤ) : ofInt R (k • A) = (k : R) • ofInt R A :=
  Matrix.ext fun _ _ => Int.cast_mul ..

@[simp] theorem ofInt_J [DecidableEq ι] : ofInt R (J ι ℤ) = J ι R := by
  ext (i | i) (j | j) <;> simp [J, one_apply]

@[simp] theorem ofInt_map (f : R →+* S) (A : Matrix ι κ ℤ) : (ofInt R A).map f = ofInt S A := by
  ext
  simp

end congruence

variable {N : ℕ} {x y : ProfiniteIntegerRing}

def residue (N : ℕ+) : ProfiniteIntegerRing →+* ZMod N := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) N).comp ProfiniteIntegerRing.subtype

theorem dvd_sub_iff (N : ℕ+) : ((N : ℕ) : ProfiniteIntegerRing) ∣ x - y ↔ residue N x = residue N y := by
  rw [← sub_eq_zero (a := residue N x), ← map_sub]
  refine Iff.trans ?_ (AbelianUniformBounds.P.CoherentResidues.three N (x - y)).symm
  simp only [nsmul_eq_mul, dvd_def]

theorem exists_int (x : ProfiniteIntegerRing) (hN : 0 < N) : ∃ k : ℤ, (N : ProfiniteIntegerRing) ∣ x - k := by
  lift N to ℕ+ using hN
  obtain ⟨k, h⟩ := ZMod.intCast_surjective (residue N x)
  exact ⟨k, (dvd_sub_iff N).2 (by simp [h])⟩

theorem eq_of_forall_dvd (h : ∀ N : ℕ, 0 < N → (N : ProfiniteIntegerRing) ∣ x - y) : x = y :=
  Subtype.ext (funext fun N => (dvd_sub_iff N).1 (h N N.pos))

theorem intCast_dvd_iff {a b : ℤ} : (a : ProfiniteIntegerRing) ∣ b ↔ a ∣ b :=
  ⟨fun ⟨x, h⟩ => AbelianUniformBounds.P.CoherentResidues.four a b x (by rw [h, zsmul_eq_mul]), Int.cast_dvd_cast _ _⟩

theorem dvd_intCast_sub_iff {a b : ℤ} : (N : ProfiniteIntegerRing) ∣ a - b ↔ (N : ℤ) ∣ a - b := by
  rw [← intCast_dvd_iff, Int.cast_natCast, Int.cast_sub]

theorem exists_limit (a : ℕ → ℤ) (h : ∀ N N' : ℕ, 0 < N' → N ∣ N' → (N : ℤ) ∣ a N - a N') :
    ∃ x : ProfiniteIntegerRing, ∀ N : ℕ, 0 < N → (N : ProfiniteIntegerRing) ∣ x - a N := by
  refine ⟨⟨fun N => a N, AbelianUniformBounds.P.CoherentResidues.mem.2 fun N N' d => ?_⟩, fun N hN => (dvd_sub_iff ⟨N, hN⟩).2 rfl⟩
  rw [ZMod.cast_intCast d, ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact h _ _ N'.pos d

theorem eventually_dvd (x : ProfiniteIntegerRing) (hN : 0 < N) : ∀ᶠ y in 𝓝 x, (N : ProfiniteIntegerRing) ∣ y - x := by
  lift N to ℕ+ using hN
  have : Continuous (residue N) := (continuous_apply N).comp continuous_subtype_val
  simpa only [dvd_sub_iff, nhds_discrete (ZMod N), tendsto_pure] using this.tendsto x

theorem denseRange_intCast : DenseRange (Int.cast : ℤ → ProfiniteIntegerRing) := fun x => by
  choose k hk using fun m : ℕ => exists_int x m.factorial_pos
  refine mem_closure_of_tendsto (b := atTop) (f := fun m => (k m : ProfiniteIntegerRing)) ?_ (.of_forall fun m => ⟨_, rfl⟩)
  refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun N => tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (N : ℕ)] with m hm
  exact (dvd_sub_iff N).1 ((Nat.cast_dvd_cast (Nat.dvd_factorial N.pos hm)).trans (hk m))

section matrices
variable {ι κ : Type}

theorem congr_ofInt {A B : Matrix ι κ ℤ} : Congr N (ofInt ProfiniteIntegerRing A) (ofInt ProfiniteIntegerRing B) ↔ Congr N A B :=
  forall₂_congr fun _ _ => dvd_intCast_sub_iff

theorem ofInt_injective : Function.Injective (ofInt ProfiniteIntegerRing : Matrix ι κ ℤ → _) := fun A B h =>
  Matrix.ext fun i j => by simpa [sub_eq_zero] using (congr_ofInt (N := 0)).1 (h ▸ .refl (ofInt ProfiniteIntegerRing A)) i j

theorem eq_of_forall_congr {u v : Matrix ι κ ProfiniteIntegerRing} (h : ∀ N, 0 < N → Congr N u v) : u = v :=
  Matrix.ext fun i j => eq_of_forall_dvd fun N hN => h N hN i j

def Represents (U : ℕ → Matrix ι κ ℤ) (u : Matrix ι κ ProfiniteIntegerRing) : Prop := ∀ N, 0 < N → Congr N u (ofInt ProfiniteIntegerRing (U N))

theorem exists_represents (u : Matrix ι κ ProfiniteIntegerRing) : ∃ U, Represents U u := by
  choose! U h using fun N (hN : 0 < N) i j => exists_int (u i j) hN
  exact ⟨fun N => of (U N), h⟩

theorem denseRange_ofInt : DenseRange (ofInt ProfiniteIntegerRing : Matrix ι κ ℤ → _) :=
  DenseRange.piMap fun _ : ι => DenseRange.piMap fun _ : κ => denseRange_intCast

theorem eventually_congr [Finite ι] [Finite κ] (u : Matrix ι κ ProfiniteIntegerRing) (hN : 0 < N) : ∀ᶠ v in 𝓝 u, Congr N v u :=
  eventually_all.2 fun i => eventually_all.2 fun j =>
    ((continuous_id.matrix_elem i j).tendsto u).eventually (eventually_dvd _ hN)

theorem eq_of_ofInt (u : Matrix ι κ ProfiniteIntegerRing) {f g : Matrix ι κ ProfiniteIntegerRing → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ U, f (ofInt ProfiniteIntegerRing U) = g (ofInt ProfiniteIntegerRing U)) : f u = g u :=
  denseRange_ofInt.induction_on u (isClosed_eq hf hg) h

end matrices

section padic
variable (p : ℕ) [hp : Fact p.Prime]

def toPadic : ProfiniteIntegerRing →+* ℤ_[p] :=
  PadicInt.lift (f := fun k => residue ⟨p ^ k, pow_pos hp.out.pos k⟩) fun k l h =>
    RingHom.ext fun x =>
      AbelianUniformBounds.P.CoherentResidues.co x (N := ⟨p ^ k, pow_pos hp.out.pos k⟩) (N' := ⟨p ^ l, pow_pos hp.out.pos l⟩) (pow_dvd_pow p h)

theorem continuous_toPadic : Continuous (toPadic p) := by
  refine continuous_iff_continuousAt.2 fun x => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
  filter_upwards [eventually_dvd x (pow_pos hp.out.pos k)] with y hy
  refine lt_of_le_of_lt ?_ hk
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
  simpa using map_dvd (toPadic p) hy

end padic

theorem e_div_eq_iff (hN : 0 < N) {a b : ℤ} : e (a / N) = e (b / N) ↔ (N : ℤ) ∣ a - b := by
  refine ⟨fun h => (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (SiegelZilberPink.ThetaGaloisAction.ex_div_eq hN h.symm), ?_⟩
  rintro ⟨k, h⟩
  have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  exact Theta.e_congr k (by rw [sub_eq_iff_eq_add'.1 h]; push_cast; field_simp)

theorem exists_cyclotomic (σ : ℂ ≃+* ℂ) : ∃ χ : ProfiniteIntegerRing, ∀ N : ℕ, 0 < N → ∀ k : ℤ,
    σ (e (1 / N)) = e (k / N) ↔ (N : ProfiniteIntegerRing) ∣ χ - k := by
  have : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (e (1 / N)) = e (k / N) := fun _ => SiegelZilberPink.ThetaGaloisAction.sig_root σ
  choose! a ha using this
  obtain ⟨χ, h⟩ := exists_limit a fun N N' hN' d => have hN := Nat.pos_of_dvd_of_pos d hN'
    (e_div_eq_iff hN).1 ((ha N hN).symm.trans (SiegelZilberPink.ThetaGaloisAction.sig_dvd hN' d (ha N' hN')))
  refine ⟨χ, fun N hN k => ?_⟩
  rw [ha N hN, e_div_eq_iff hN, ← dvd_intCast_sub_iff, ← dvd_add_right (h N hN), sub_add_sub_cancel]

theorem map_e_div {σ : ℂ ≃+* ℂ} {k : ℤ} (h : σ (e (1 / N)) = e (k / N)) (a : ℤ) :
    σ (e (a / N)) = e ((k * a : ℤ) / N) := by
  rw [div_eq_mul_one_div, mul_comm k, Int.cast_mul, mul_div_assoc (a : ℂ) k]
  exact SiegelZilberPink.ThetaGaloisAction.sig_pow h a

def cyclotomic : (ℂ ≃+* ℂ) →* ProfiniteIntegerRing where
  toFun σ := (exists_cyclotomic σ).choose
  map_one' := eq_of_forall_dvd fun N hN => by
    simpa only [Int.cast_one] using ((exists_cyclotomic 1).choose_spec N hN 1).1 (by simp)
  map_mul' σ σ' := eq_of_forall_dvd fun N hN => by
    have H σ := (exists_cyclotomic σ).choose_spec N hN
    choose k hk using fun σ => exists_int (exists_cyclotomic σ).choose hN
    have h σ := (H σ _).2 (hk σ)
    have := (H (σ * σ') (k σ * k σ')).1 (by rw [← map_e_div (h σ), ← h]; rfl)
    simpa only [Int.cast_mul, sub_sub_sub_cancel_right] using this.sub (dvd_mul_sub_mul (hk σ) (hk σ'))

theorem cyclotomic_spec {σ : ℂ ≃+* ℂ} (hN : 0 < N) {k : ℤ} :
    σ (e (1 / N)) = e (k / N) ↔ (N : ProfiniteIntegerRing) ∣ cyclotomic σ - k := (exists_cyclotomic σ).choose_spec N hN k

variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
def padicCyclotomic (σ : ℂ ≃+* ℂ) : ℤ_[p]ˣ := ((toPadic p).toMonoidHom.comp cyclotomic).toHomUnits σ

theorem map_stdChar (σ : ℂ ≃+* ℂ) (t : ℚ_[p]) :
    σ (stdChar p t) = stdChar p ((padicCyclotomic p σ : ℤ_[p]) * t) := by
  obtain ⟨r, ⟨j, a, ha⟩, hr⟩ := exists_awayInt_near t
  have hN := pow_pos hp.out.pos j
  obtain ⟨k, hk⟩ := exists_int (cyclotomic σ) hN
  obtain ⟨c, hc⟩ : (p : ℤ_[p]) ^ j ∣ toPadic p (cyclotomic σ) - k := by simpa using map_dvd (toPadic p) hk
  have hr' : (r : ℂ) = a / (p ^ j : ℕ) :=
    eq_div_of_mul_eq (Nat.cast_ne_zero.2 hN.ne') (by rw [mul_comm]; exact_mod_cast ha)
  rw [stdChar_eq ⟨j, a, ha⟩ hr, stdChar_eq (r := k * r) (mul_mem (intCast_mem _ _) ⟨j, a, ha⟩), Rat.cast_mul,
    hr', map_e_div ((cyclotomic_spec hN).2 hk)]
  · simp [mul_div_assoc]
  · have h₁ : (toPadic p (cyclotomic σ) : ℚ_[p]) - k = p ^ j * c := by
      simpa using congrArg ((↑) : ℤ_[p] → ℚ_[p]) hc
    have h₂ : (p : ℚ_[p]) ^ j * r = a := by exact_mod_cast congrArg (Rat.cast : ℚ → ℚ_[p]) ha
    have : (toPadic p (cyclotomic σ) : ℚ_[p]) * (t - r) + c * a ∈ PadicInt.subring p :=
      add_mem (mul_mem (toPadic p _).2 hr) (mul_mem c.2 (intCast_mem _ _))
    refine le_of_eq_of_le (congrArg _ ?_) this
    change (toPadic p (cyclotomic σ) : ℚ_[p]) * t - _ = _
    push_cast
    linear_combination r * h₁ + c * h₂

end MainClauses.AnabelianReciprocity.Forms.Siegel.Galois
