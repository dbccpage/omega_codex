import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CurveStepStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.BigMonodromyStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.CompatibleSystems
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.HilbertIrreducibility
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.QuadraticExtension
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.F
open PolarisedDeformation DworkFamily

structure ResidualMatchFqHypotheses (N n u p f l : ℕ) [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
    {Jp : Jac p jp} {Jl : Jac l jl} (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) (c : Qb)
    (ρb : Rep n (kl p)) (Y : Fld) : Prop where
  par : Par N n u
  pl : p ≠ l
  pN : ¬ p ∣ N
  lN : ¬ l ∣ N
  pf : p ^ f ≡ 1 [MOD N]
  l1 : l ≡ 1 [MOD N]
  pfn : ¬ p ^ f ≡ 1 [MOD n]
  p2 : p ≠ 2
  fd : Fd L
  k0 : K0 N n u ≤ L
  om : ∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)
  const_mem_plusField : c ∈ kp L
  c0 : c ≠ 0
  rho : ResidualRepHypotheses N n p L ρb
  big : HasBigProjectiveRationalImage p L ρb
  exists_not_fix_cyclotomic : ∃ g ∈ Gal L, g ∉ Gal (cyc N)
  np : n < p
  atl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → UnitAt P c ∧ loc (kp L) P ≤ Gal L ∧ ∀ g ∈ Dec P ⊓ Gal L,
    (∃ a : kl p, (ρb g).val = a • 1) ∧ ∃ a : kl p, (red (Fp.R c 0) g).val = a • 1
  fY : FiniteDimensional ℚ Y
  gY : GalOver ⊥ Y
  lY : L ≤ Y

def QuadraticStepKeepsDisjoint : Prop := ∀ (L Lp Y : Fld) (T : Set (Ideal Zb)), Fd L → TR Lp → GalOver (kp L) Lp →
  (∀ P ∈ T, P.IsMaximal) → (∃ B : Finset ℕ, ∀ P ∈ T, ¬ Off B P) →
  FiniteDimensional ℚ Y → GalOver ⊥ Y → L ≤ Y → LinearlyDisjointFromGalois L (Lp ⊔ L) Y →
  ∃ L1 : Fld, Step 2 L L1 ∧ RamSpl L1 (Lp ⊔ kp L1) ∧ GalOver (kp L1) (Lp ⊔ kp L1) ∧ TR (Lp ⊔ kp L1) ∧
    (Lp ⊔ kp L1) ⊔ L1 = Lp ⊔ L1 ∧ (∀ P ∈ T, loc L P ≤ Gal L1) ∧ LinearlyDisjointFromGalois L (Lp ⊔ L1) Y

def BigImageTwistStable : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) (ρb : Rep n (kl l)) (η : G → (kl l)ˣ),
  IsHom (Gal K ⊓ Gal (cyc l) : Subgroup G) ρb → IsHom (Gal K) η → Sm (Gal K) η → Big K ρb → Big K (TensorProductLifting.tw ρb η)

def AuxiliaryChoiceBigImage : Prop := ∀ (n p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] [IsCMField F] (ιp : Ql p ≃+* ℂ)
  (r : Rep n (Ol p)) (J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j)
  (Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), Par N n u → ¬ l ∣ N → Fam N n u l j (J l j))
  (C : ℕ) (Cl : ℕ → ℕ) (φ₀ : Qb →+* ℂ), n.Prime → n ≠ 2 → p ≠ 2 → p ≠ n → n < p → C < p → ¬ p ≡ 1 [MOD n] →
  IsRep (Gal F) r → PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen r) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P r) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P →
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal F ⊓ Gal N, r g = 1) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r (PolarisedDeformation.eta p n)) →
  PolarisedDeformation.Big F (red r) → HasBigProjectiveRationalImage p F (red r) →
  ∃ B₀ : Finset (AutomorphicTensorProduct.Pl F), ∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ →
    ∃ (L : Fld) (_ : NumberField L) (e f u l : ℕ) (_ : Fact l.Prime) (ιl : Ql l ≃+* ℂ)
      (hpar : Par e n u) (hp : ¬ p ∣ e) (hl : ¬ l ∣ e) (c : Qb) (X : GL (Fin n) (Ol p))
      (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (D₀ : Set (Ideal Zb)) (Y : Fld),
      FieldTower₃ Q.k L ∧ C < l ∧ Cl e < l ∧ p ^ (f * n ^ 2) < l ∧ 0 < f ∧ e.Prime ∧ PolarisedDeformation.PrimeOrderBound n < e ∧
      orderOf (u : ZMod e) = n ∧ ¬ n ∣ e ∧
      (∀ a b : ℕ, (p : ZMod e) ^ a * (u : ZMod e) ^ b ≠ -1) ∧
      (∀ a b : ℕ, (p : ZMod e) ^ a = (u : ZMod e) ^ b → (p : ZMod e) ^ a = 1) ∧
      ResidualMatchFqHypotheses e n u p f l (Fm p (jOf ιp φ₀) e u hpar hp) (Fm l (jOf ιl φ₀) e u hpar hl) L c
        (red (TensorProductLifting.tw (cj X r) ψp)) Y ∧
      PrimeSwitchHypotheses e n u p l (jOf ιp φ₀) (jOf ιl φ₀) ιp ιl (J p (jOf ιp φ₀)) (J l (jOf ιl φ₀))
        (Fm p (jOf ιp φ₀) e u hpar hp) (Fm l (jOf ιl φ₀) e u hpar hl) (Cl e) L c (cj X r) ψp ψl D₀ e ∧
      (∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → Big K' (red (cj X r)) ∧
        Big K' (red (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) e u hpar hl).R c 0) fun g => (ψl g)⁻¹))) ∧
      UnramifiedAtNonsplitPlaces Q.k p r

def FontaineMazurBigImageAssembly : Prop := DworkFamilyAndJacobiCharsExist → BigMonodromyGoursatFormFq → GoursatOfBigMonodromyFq → ResidualMatchFq → SWc → GaloisAutomorphicDescent → DescTC → BiquadraticCMDescent → QuadraticStepKeepsDisjoint → BigImageTwistStable → AuxiliaryChoiceBigImage → FontaineMazurBigImage
end DworkFamily.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.F.BigImageTwists

variable {n l : ℕ} [Fact l.Prime]

local instance : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl

lemma tw_val (r : Rep n (kl l)) (η : G → (kl l)ˣ) (g : G) :
    (TensorProductLifting.tw r η g).val = (η g : kl l) • (r g).val := by
  rw [Matrix.smul_eq_diagonal_mul]; rfl

lemma tw_hom {H : Subgroup G} {r : Rep n (kl l)} {η : G → (kl l)ˣ} (hr : IsHom H r) (hη : IsHom H η) :
    IsHom H (TensorProductLifting.tw r η) := fun a ha b hb => by
  apply Units.ext
  rw [Units.val_mul, tw_val, tw_val, tw_val, hr a ha b hb, hη a ha b hb, Units.val_mul, Units.val_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

lemma tw_conj (r : Rep n (kl l)) (η : G → (kl l)ˣ) (g : G) (x : Matrix (Fin n) (Fin n) (kl l)) :
    (TensorProductLifting.tw r η g).val * x * (TensorProductLifting.tw r η g)⁻¹.val = (r g).val * x * (r g)⁻¹.val := by
  have h : ((r g).val * x * (r g)⁻¹.val) * (TensorProductLifting.tw r η g).val = (TensorProductLifting.tw r η g).val * x := by
    rw [tw_val, Matrix.mul_smul, Matrix.smul_mul, mul_assoc _ (r g)⁻¹.val, Units.inv_mul, mul_one]
  rw [← h, mul_assoc, Units.mul_inv, mul_one]

lemma cast_ne {d : ℕ} (h : ¬ l ∣ d) : (d : kl l) ≠ 0 := fun e =>
  h ((CharP.cast_eq_zero_iff (kl l) l d).1 e)

lemma order_prime {x : (kl l)ˣ} {m : ℕ} (m0 : 0 < m) (hx : x ^ m = 1) : ¬ l ∣ orderOf x := by
  rintro ⟨t, ht⟩
  have ho : 0 < orderOf x := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨m, m0, hx⟩)
  have lp : l.Prime := Fact.out
  have t0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at ht; omega)
  have h1 : ((x ^ t : (kl l)ˣ) : kl l) ^ l = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, ← ht, pow_orderOf_eq_one]; rfl
  have h2 : ((x ^ t : (kl l)ˣ) : kl l) = 1 := by
    have : (((x ^ t : (kl l)ˣ) : kl l) - 1) ^ l = 0 := by
      rw [sub_pow_char, h1, one_pow, sub_self]
    exact sub_eq_zero.1 (pow_eq_zero_iff lp.ne_zero |>.1 this)
  have h3 : x ^ t = 1 := Units.ext h2
  have := orderOf_dvd_of_pow_eq_one h3
  have := Nat.le_of_dvd t0 this
  have : t < orderOf x := by rw [ht]; nlinarith [lp.two_le]
  omega

section main
variable {H : Subgroup G} {r : Rep n (kl l)} {η : G → (kl l)ˣ}

def pick {β : Type} [Zero β] (H : Subgroup G) (r : Rep n (kl l)) (f : G → β) (x : GL (Fin n) (kl l)) : β :=
  if h : ∃ g ∈ H, r g = x then f h.choose else 0

lemma pick_spec {β : Type} [Zero β] (f : G → β) {g : G} (hg : g ∈ H) :
    ∃ g₁ ∈ H, r g₁ = r g ∧ pick H r f (r g) = f g₁ := by
  have h : ∃ g' ∈ H, r g' = r g := ⟨g, hg, rfl⟩
  exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2, dif_pos h⟩

lemma tw_pow_ker (hr : IsHom H r) (hη : IsHom H η) {a : G} (ha : a ∈ H) (h1 : r a = 1) {d : ℕ}
    (hd : η a ^ d = 1) : TensorProductLifting.tw r η (a ^ d) = TensorProductLifting.tw r η 1 := by
  apply Units.ext
  rw [tw_val, tw_val, hr.pow ha, hη.pow ha, hd, h1, hr.one, hη.one, one_pow]

theorem clause1 (hr : IsHom H r) (hη : IsHom H η) (hd : ∀ g ∈ H, ∃ d : ℕ, ¬ l ∣ d ∧ η g ^ d = 1)
    (h1 : ∀ c : GL (Fin n) (kl l) → kl l, (∀ g ∈ r '' H, ∀ h ∈ r '' H, c (g * h) = c g + c h) →
      ∀ g ∈ r '' H, c g = 0)
    (c : GL (Fin n) (kl l) → kl l)
    (hc : ∀ g ∈ TensorProductLifting.tw r η '' H, ∀ h ∈ TensorProductLifting.tw r η '' H, c (g * h) = c g + c h) :
    ∀ g ∈ TensorProductLifting.tw r η '' H, c g = 0 := by
  have ht := tw_hom hr hη
  set f : G → kl l := fun g => c (TensorProductLifting.tw r η g) with hf
  have add : ∀ g ∈ H, ∀ h ∈ H, f (g * h) = f g + f h := fun g hg h hh => by
    simp only [hf, ht g hg h hh]; exact hc _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
  have f1 : f 1 = 0 := by
    have := add 1 H.one_mem 1 H.one_mem
    simpa using this
  have fp : ∀ a ∈ H, ∀ m : ℕ, f (a ^ m) = m * f a := fun a ha m => by
    induction m with
    | zero => simpa using f1
    | succ m ih => rw [pow_succ, add _ (H.pow_mem ha m) _ ha, ih]; push_cast; ring
  have ker : ∀ a ∈ H, r a = 1 → f a = 0 := fun a ha h => by
    obtain ⟨d, d1, d2⟩ := hd a ha
    have e : f (a ^ d) = f 1 := by simp only [hf, tw_pow_ker hr hη ha h d2]
    rw [fp a ha, f1] at e
    exact (mul_eq_zero.1 e).resolve_left (cast_ne d1)
  have desc : ∀ g ∈ H, ∀ h ∈ H, r g = r h → f g = f h := fun g hg h hh e => by
    have a1 : g⁻¹ * h ∈ H := H.mul_mem (H.inv_mem hg) hh
    have a2 : r (g⁻¹ * h) = 1 := by
      rw [hr _ (H.inv_mem hg) _ hh, hr.inv hg, e, inv_mul_cancel]
    have := add g hg _ a1
    rw [mul_inv_cancel_left, ker _ a1 a2, add_zero] at this
    exact this.symm
  have spec : ∀ g ∈ H, pick H r f (r g) = f g := fun g hg => by
    obtain ⟨g₁, a, b, e⟩ := pick_spec (r := r) f hg
    rw [e]; exact desc _ a _ hg b
  have := h1 (pick H r f) (by
    rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
    rw [← hr g hg h hh, spec _ (H.mul_mem hg hh), spec _ hg, spec _ hh, add g hg h hh])
  rintro _ ⟨g, hg, rfl⟩
  have e := this _ ⟨g, hg, rfl⟩
  rw [spec _ hg] at e
  exact e

theorem clause2 (hr : IsHom H r) (hη : IsHom H η) (hd : ∀ g ∈ H, ∃ d : ℕ, ¬ l ∣ d ∧ η g ^ d = 1)
    (h2 : ∀ c : GL (Fin n) (kl l) → Matrix (Fin n) (Fin n) (kl l),
      (∀ g ∈ r '' H, ∀ h ∈ r '' H, ∃ a : kl l, c (g * h) = c g + g.val * c h * g⁻¹.val + a • 1) →
      ∃ X, ∀ g ∈ r '' H, ∃ a : kl l, c g = g.val * X * g⁻¹.val - X + a • 1)
    (c : GL (Fin n) (kl l) → Matrix (Fin n) (Fin n) (kl l))
    (hc : ∀ g ∈ TensorProductLifting.tw r η '' H, ∀ h ∈ TensorProductLifting.tw r η '' H,
      ∃ a : kl l, c (g * h) = c g + g.val * c h * g⁻¹.val + a • 1) :
    ∃ X, ∀ g ∈ TensorProductLifting.tw r η '' H, ∃ a : kl l, c g = g.val * X * g⁻¹.val - X + a • 1 := by
  have ht := tw_hom hr hη
  set f : G → Matrix (Fin n) (Fin n) (kl l) := fun g => c (TensorProductLifting.tw r η g) with hf
  have add : ∀ g ∈ H, ∀ h ∈ H, ∃ a : kl l,
      f (g * h) = f g + (r g).val * f h * (r g)⁻¹.val + a • 1 := fun g hg h hh => by
    obtain ⟨a, e⟩ := hc _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
    rw [tw_conj, ← ht g hg h hh] at e
    exact ⟨a, e⟩
  have f1 : ∃ s : kl l, f 1 = s • 1 := by
    obtain ⟨a, e⟩ := add 1 H.one_mem 1 H.one_mem
    simp only [hr.one, mul_one, Units.val_one, one_mul, inv_one] at e
    refine ⟨-a, ?_⟩
    have : f 1 + a • 1 = 0 := by
      have e' : f 1 + (f 1 + a • 1) = f 1 + 0 := by rw [add_zero, ← add_assoc]; exact e.symm
      exact add_left_cancel e'
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left this
  have fp : ∀ a ∈ H, r a = 1 → ∀ m : ℕ, ∃ s : kl l, f (a ^ m) = (m : kl l) • f a + s • 1 :=
    fun a ha h m => by
    induction m with
    | zero => obtain ⟨s, e⟩ := f1; exact ⟨s, by simpa using e⟩
    | succ m ih =>
      obtain ⟨s, e⟩ := ih
      obtain ⟨t, e'⟩ := add _ (H.pow_mem ha m) _ ha
      rw [hr.pow ha, h, one_pow] at e'
      refine ⟨s + t, ?_⟩
      rw [pow_succ, e', e]
      simp only [Units.val_one, one_mul, mul_one, inv_one]
      push_cast
      rw [add_smul, add_smul, one_smul]
      abel
  have ker : ∀ a ∈ H, r a = 1 → ∃ s : kl l, f a = s • 1 := fun a ha h => by
    obtain ⟨d, d1, d2⟩ := hd a ha
    obtain ⟨s, e⟩ := fp a ha h d
    obtain ⟨t, e1⟩ := f1
    have e2 : f (a ^ d) = f 1 := by simp only [hf, tw_pow_ker hr hη ha h d2]
    rw [e, e1] at e2
    have e3 : (d : kl l) • f a = (t - s) • 1 := by
      rw [sub_smul]; exact eq_sub_of_add_eq e2
    refine ⟨(d : kl l)⁻¹ * (t - s), ?_⟩
    rw [mul_smul, ← e3, smul_smul, inv_mul_cancel₀ (cast_ne d1), one_smul]
  have desc : ∀ g ∈ H, ∀ h ∈ H, r g = r h → ∃ s : kl l, f h = f g + s • 1 := fun g hg h hh e => by
    have a1 : g⁻¹ * h ∈ H := H.mul_mem (H.inv_mem hg) hh
    have a2 : r (g⁻¹ * h) = 1 := by
      rw [hr _ (H.inv_mem hg) _ hh, hr.inv hg, e, inv_mul_cancel]
    obtain ⟨s, es⟩ := ker _ a1 a2
    obtain ⟨t, et⟩ := add g hg _ a1
    rw [mul_inv_cancel_left, es, Matrix.mul_smul, Matrix.smul_mul, mul_one, Units.mul_inv] at et
    exact ⟨s + t, by rw [et, add_smul, add_assoc]⟩
  obtain ⟨X, hX⟩ := h2 (pick H r f) (by
    rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
    obtain ⟨g₁, a1, b1, e1⟩ := pick_spec (r := r) f hg
    obtain ⟨h₁, a2, b2, e2⟩ := pick_spec (r := r) f hh
    obtain ⟨k₁, a3, b3, e3⟩ := pick_spec (r := r) f (H.mul_mem hg hh)
    have b4 : r (g₁ * h₁) = r k₁ := by rw [hr _ a1 _ a2, b1, b2, b3, hr g hg h hh]
    obtain ⟨s, es⟩ := desc _ (H.mul_mem a1 a2) _ a3 b4
    obtain ⟨t, et⟩ := add _ a1 _ a2
    refine ⟨s + t, ?_⟩
    rw [← hr g hg h hh, e3, e1, e2, es, et, b1, add_smul]
    abel)
  refine ⟨X, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨g₁, a1, b1, e1⟩ := pick_spec (r := r) f hg
  obtain ⟨s, es⟩ := desc _ a1 _ hg b1
  obtain ⟨t, et⟩ := hX _ ⟨g, hg, rfl⟩
  refine ⟨s + t, ?_⟩
  have e0 : c (TensorProductLifting.tw r η g) = f g := rfl
  rw [e0, es, ← e1, et, tw_conj, add_smul]
  abel

theorem clause3 (hr : IsHom H r) (hη : IsHom H η) (hd : ∀ g ∈ H, ∃ d : ℕ, 0 < d ∧ η g ^ d = 1)
    (h3 : ∀ V : Submodule (kl l) (Matrix (Fin n) (Fin n) (kl l)), V ≠ ⊥ →
      (∀ g ∈ r '' H, ∀ x ∈ V, g.val * x * g⁻¹.val ∈ V) →
      (∀ V' ≤ V, (∀ g ∈ r '' H, ∀ x ∈ V', g.val * x * g⁻¹.val ∈ V') → V' = ⊥ ∨ V' = V) →
      ∃ σ ∈ r '' H, ¬ l ∣ orderOf σ ∧ ∃ (α : kl l) (e : Matrix (Fin n) (Fin n) (kl l)), e * e = e ∧
        σ.val * e = α • e ∧ e * σ.val = α • e ∧ (∀ v, σ.val *ᵥ v = α • v → e *ᵥ v = v) ∧
        ∃ x ∈ V, (e * x).trace ≠ 0)
    (V : Submodule (kl l) (Matrix (Fin n) (Fin n) (kl l))) (V0 : V ≠ ⊥)
    (hV : ∀ g ∈ TensorProductLifting.tw r η '' H, ∀ x ∈ V, g.val * x * g⁻¹.val ∈ V)
    (hS : ∀ V' ≤ V, (∀ g ∈ TensorProductLifting.tw r η '' H, ∀ x ∈ V', g.val * x * g⁻¹.val ∈ V') → V' = ⊥ ∨ V' = V) :
    ∃ σ ∈ TensorProductLifting.tw r η '' H, ¬ l ∣ orderOf σ ∧ ∃ (α : kl l) (e : Matrix (Fin n) (Fin n) (kl l)), e * e = e ∧
      σ.val * e = α • e ∧ e * σ.val = α • e ∧ (∀ v, σ.val *ᵥ v = α • v → e *ᵥ v = v) ∧
      ∃ x ∈ V, (e * x).trace ≠ 0 := by
  have tr : ∀ W : Submodule (kl l) (Matrix (Fin n) (Fin n) (kl l)),
      (∀ g ∈ TensorProductLifting.tw r η '' H, ∀ x ∈ W, g.val * x * g⁻¹.val ∈ W) ↔
      ∀ g ∈ r '' H, ∀ x ∈ W, g.val * x * g⁻¹.val ∈ W := fun W => by
    constructor
    · rintro h _ ⟨g, hg, rfl⟩ x hx
      rw [← tw_conj r η]; exact h _ ⟨g, hg, rfl⟩ x hx
    · rintro h _ ⟨g, hg, rfl⟩ x hx
      rw [tw_conj]; exact h _ ⟨g, hg, rfl⟩ x hx
  obtain ⟨_, ⟨g, hg, rfl⟩, ho, α, e, e1, e2, e3, e4, e5⟩ :=
    h3 V V0 ((tr V).1 hV) fun V' hV' h => hS V' hV' ((tr V').2 h)
  have hu : (η g : kl l) ≠ 0 := (η g).ne_zero
  refine ⟨_, ⟨g, hg, rfl⟩, ?_, (η g : kl l) * α, e, e1, ?_, ?_, ?_, e5⟩
  · obtain ⟨d, d0, hd1⟩ := hd g hg
    have lp : l.Prime := Fact.out
    have hm : 0 < orderOf (r g) := Nat.pos_of_ne_zero fun h => ho (h ▸ dvd_zero l)
    have hd2 := order_prime d0 hd1
    have hp : TensorProductLifting.tw r η g ^ (orderOf (r g) * orderOf (η g)) = 1 := by
      have hc : ∀ m : ℕ, (TensorProductLifting.tw r η g ^ m).val = ((η g : kl l) ^ m) • ((r g) ^ m).val := fun m => by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, Units.val_mul, ih, tw_val, pow_succ, pow_succ, Units.val_mul, Matrix.smul_mul,
            Matrix.mul_smul, smul_smul]
      apply Units.ext
      have A : (η g : kl l) ^ (orderOf (r g) * orderOf (η g)) = 1 := by
        rw [mul_comm, pow_mul, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, one_pow]
      have B : r g ^ (orderOf (r g) * orderOf (η g)) = 1 := by rw [pow_mul, pow_orderOf_eq_one, one_pow]
      rw [hc, A, B, one_smul, Units.val_one]
    intro hl
    have := hl.trans (orderOf_dvd_of_pow_eq_one hp)
    exact (lp.dvd_mul.1 this).elim ho hd2
  · rw [tw_val, Matrix.smul_mul, e2, smul_smul]
  · rw [tw_val, Matrix.mul_smul, e3, smul_smul]
  · intro v hv
    apply e4
    rw [tw_val, Matrix.smul_mulVec, mul_smul] at hv
    exact smul_right_injective _ hu hv

theorem adequate_tw (hr : IsHom H r) (hη : IsHom H η) (hd : ∀ g ∈ H, ∃ d : ℕ, 0 < d ∧ η g ^ d = 1)
    (hA : Adequate (r '' H)) : Adequate (TensorProductLifting.tw r η '' H) := by
  have hd' : ∀ g ∈ H, ∃ d : ℕ, ¬ l ∣ d ∧ η g ^ d = 1 := fun g hg => by
    obtain ⟨d, d0, e⟩ := hd g hg
    exact ⟨orderOf (η g), order_prime d0 e, pow_orderOf_eq_one _⟩
  exact ⟨clause1 hr hη hd' hA.1, clause2 hr hη hd' hA.2.1, clause3 hr hη hd hA.2.2⟩

theorem irr_tw (hA : Irr H r) : Irr H (TensorProductLifting.tw r η) := fun V hV => hA V fun h hh v hv => by
  have e := V.smul_mem ((η h)⁻¹ : (kl l)ˣ).val (hV h hh v hv)
  rwa [tw_val, Matrix.smul_mulVec, smul_smul, Units.inv_mul, one_smul] at e

end main
end DworkFamily.F.BigImageTwists

namespace DworkFamily.F
open DworkFamily.F.BigImageTwists

theorem big_image_twist_stable : BigImageTwistStable := by
  intro l n _ K ρb η hr hη hs hB
  obtain ⟨N, hN, hk⟩ := hs
  have : Finite (G ⧸ Gal N) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal _)
  have : (Gal N).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hη' := hη.mono (H' := Gal K ⊓ Gal (cyc l)) inf_le_left
  refine ⟨irr_tw hB.1, adequate_tw hr hη' (fun g hg => ?_) hB.2.1, hB.2.2⟩
  obtain ⟨e, e0, -, he⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := Gal N)) g
  exact ⟨e, e0, by rw [← hη.pow hg.1]; exact hk _ ((Gal K).pow_mem hg.1 e) he⟩

end DworkFamily.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.F
open PolarisedDeformation DworkFamily

structure ResidualRepHypothesesFq (N n p q : ℕ) [Fact p.Prime] (L : Fld) (ρb : Rep n (kl p)) : Prop where
  hom : IsHom (Gal L) ρb
  sm : Sm (Gal L) ρb
  fix : ∃ (ρ₀ : Rep n (kl p)) (χ : G → (kl p)ˣ), IsHom (Gal L) ρ₀ ∧ (∀ g ∈ Gal L, C.Fix q (ρ₀ g).val) ∧
    ∀ g ∈ Gal L, (ρb g).val = (χ g : kl p) • (ρ₀ g).val
  irr : Irr (Gal L) ρb
  pol : ∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ Jm : GL (Fin n) (kl p), ∀ g ∈ Gal L, ∀ b : ZMod p, ActsOnRootsOfUnityByPow p g b →
    ((b.val : ℕ) : kl p) ^ (N - 2) • (ρb (s * g * s⁻¹)).val = Jm.val * ((ρb g)⁻¹.val)ᵀ * Jm⁻¹.val

def ResidualMatchAnyImage : Prop := ∀ (N n u p f l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p) (jl : Qb →+* Ql l)
  (Jp : Jac p jp) (Jl : Jac l jl) (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) (c : Qb)
  (ρb : Rep n (kl p)) (Y : Fld),
  Par N n u → ¬ p ∣ N → ¬ l ∣ N → l ≡ 1 [MOD N] → ¬ p ^ f ≡ 1 [MOD n] → p ≠ 2 → n < p →
  (∃ f', f' ∣ f ∧ 0 < f' ∧ BigMonodromyGoursatFq Fp Fl (p ^ f') ∧ ResidualRepHypothesesFq N n p (p ^ f') L ρb) → Fd L → K0 N n u ≤ L →
  (∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)) →
  c ∈ kp L → c ≠ 0 →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → UnitAt P c ∧ loc (kp L) P ≤ Gal L ∧ ∀ g ∈ Dec P ⊓ Gal L,
    (∃ a : kl p, (ρb g).val = a • 1) ∧ ∃ a : kl p, (red (Fp.R c 0) g).val = a • 1) →
  FiniteDimensional ℚ Y → GalOver ⊥ Y → L ≤ Y →
  ∃ (Lp : Fld) (τ : Qb) (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ),
    ResOut N L ∅ p l c Fp.R Fl.R ρb Lp τ η η' ∧ LinearlyDisjointFromGalois L (Lp ⊔ L) Y

def PrimesWithOrderDivisible : Prop := ∀ n p a B : ℕ, n.Prime → n ≠ 2 → p.Prime → p ≠ n → Odd a → Nat.Coprime a n →
  ¬ p ^ a ≡ 1 [MOD n] → ∃ e : ℕ, e.Prime ∧ B < e ∧ e ≡ 1 [MOD n] ∧ e ≠ p ∧ a ∣ orderOf (p : ZMod e) ∧
    Odd (orderOf (p : ZMod e)) ∧ Nat.Coprime (orderOf (p : ZMod e)) n ∧ ¬ p ^ orderOf (p : ZMod e) ≡ 1 [MOD n]

def FontaineMazurAdequateImage : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  [IsCMField F] (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) (a : ℕ), C < p → Odd a → Nat.Coprime a n →
  ¬ p ^ a ≡ 1 [MOD n] → (∀ g ∈ Gal F, (red r g).val.trace ^ (p ^ a) = (red r g).val.trace) →
  IsRep (Gal F) r → PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen r) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P r) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P →
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal F ⊓ Gal N, r g = 1) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r (PolarisedDeformation.eta p n)) →
  PolarisedDeformation.Big F (red r) →
  ∃ π : Cusp F (Fin n), PolarisedDeformation.W0 π ∧ PolarisedDeformation.IsAttachedIntegerExponent π ι (PolarisedDeformation.hf n) r
end DworkFamily.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.F
open PolarisedDeformation DworkFamily

structure ResHg (N n u p f l : ℕ) [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
    {Jp : Jac p jp} {Jl : Jac l jl} (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) (c : Qb)
    (ρb : Rep n (kl p)) (Y : Fld) : Prop where
  par : Par N n u
  pl : p ≠ l
  pN : ¬ p ∣ N
  lN : ¬ l ∣ N
  pf : p ^ f ≡ 1 [MOD N]
  l1 : l ≡ 1 [MOD N]
  pfn : ¬ p ^ f ≡ 1 [MOD n]
  p2 : p ≠ 2
  np : n < p
  fd : Fd L
  k0 : K0 N n u ≤ L
  om : ∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)
  const_mem_plusField : c ∈ kp L
  c0 : c ≠ 0
  rho : ResidualRepHypothesesFq N n p (p ^ f) L ρb
  atl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → UnitAt P c ∧ loc (kp L) P ≤ Gal L ∧ ∀ g ∈ Dec P ⊓ Gal L,
    (∃ a : kl p, (ρb g).val = a • 1) ∧ ∃ a : kl p, (red (Fp.R c 0) g).val = a • 1
  fY : FiniteDimensional ℚ Y
  gY : GalOver ⊥ Y
  lY : L ≤ Y

def AuxiliaryChoiceAdequateImage : Prop := ∀ (n p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] [IsCMField F] (ιp : Ql p ≃+* ℂ)
  (r : Rep n (Ol p)) (a : ℕ) (J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j)
  (Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), Par N n u → ¬ l ∣ N → Fam N n u l j (J l j))
  (C : ℕ) (Cl : ℕ → ℕ) (φ₀ : Qb →+* ℂ), n.Prime → n ≠ 2 → p ≠ 2 → p ≠ n → n < p → C < p →
  Odd a → Nat.Coprime a n → ¬ p ^ a ≡ 1 [MOD n] → (∀ g ∈ Gal F, (red r g).val.trace ^ (p ^ a) = (red r g).val.trace) →
  IsRep (Gal F) r → PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen r) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P r) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P →
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal F ⊓ Gal N, r g = 1) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r (PolarisedDeformation.eta p n)) →
  PolarisedDeformation.Big F (red r) →
  ∃ B₀ : Finset (AutomorphicTensorProduct.Pl F), ∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ →
    ∃ (L : Fld) (_ : NumberField L) (e f u l : ℕ) (_ : Fact l.Prime) (ιl : Ql l ≃+* ℂ)
      (hpar : Par e n u) (hp : ¬ p ∣ e) (hl : ¬ l ∣ e) (c : Qb) (X : GL (Fin n) (Ol p))
      (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (D₀ : Set (Ideal Zb)) (Y : Fld),
      FieldTower₃ Q.k L ∧ C < l ∧ Cl e < l ∧ p ^ (f * n ^ 2) < l ∧ 0 < f ∧ f = orderOf (p : ZMod e) ∧ e.Prime ∧
      PolarisedDeformation.PrimeOrderBound n < e ∧ orderOf (u : ZMod e) = n ∧ ¬ n ∣ e ∧
      (∀ a b : ℕ, (p : ZMod e) ^ a * (u : ZMod e) ^ b ≠ -1) ∧
      (∀ a b : ℕ, (p : ZMod e) ^ a = (u : ZMod e) ^ b → (p : ZMod e) ^ a = 1) ∧
      ResHg e n u p f l (Fm p (jOf ιp φ₀) e u hpar hp) (Fm l (jOf ιl φ₀) e u hpar hl) L c
        (red (TensorProductLifting.tw (cj X r) ψp)) Y ∧
      PrimeSwitchHypotheses e n u p l (jOf ιp φ₀) (jOf ιl φ₀) ιp ιl (J p (jOf ιp φ₀)) (J l (jOf ιl φ₀))
        (Fm p (jOf ιp φ₀) e u hpar hp) (Fm l (jOf ιl φ₀) e u hpar hl) (Cl e) L c (cj X r) ψp ψl D₀ e ∧
      (∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → Big K' (red (cj X r)) ∧
        Big K' (red (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) e u hpar hl).R c 0) fun g => (ψl g)⁻¹))) ∧
      UnramifiedAtNonsplitPlaces Q.k p r

def FontaineMazurAdequateAssembly : Prop := DworkFamilyAndJacobiCharsExist → BigMonodromyGoursatFormFq → GoursatOfBigMonodromyFq → ResidualMatchAnyImage → SWc → GaloisAutomorphicDescent → DescTC → BiquadraticCMDescent → QuadraticStepKeepsDisjoint → BigImageTwistStable → AuxiliaryChoiceAdequateImage → FontaineMazurAdequateImage
end DworkFamily.F
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain

noncomputable section
namespace DworkFamily.F
namespace DisjointnessStep
open PolarisedDeformation DworkFamily

theorem disj_step {L Lp L1 Y : Fld} (d : LinearlyDisjointFromGalois L (Lp ⊔ L) Y) (d1 : LinearlyDisjointFromGalois L L1 (Lp ⊔ Y)) : LinearlyDisjointFromGalois L (Lp ⊔ L1) Y := by
  intro g hg
  obtain ⟨a, ha, hay⟩ := d g hg
  obtain ⟨haLp, haL⟩ := mem_Gal_sup.1 ha
  obtain ⟨b, hb, hbc⟩ := d1 a haL
  obtain ⟨hcLp, hcY⟩ := mem_Gal_sup.1 hbc
  have hbLp : b ∈ Gal Lp := by
    have := mul_mem haLp (inv_mem hcLp)
    simpa [mul_assoc] using this
  refine ⟨b, mem_Gal_sup.2 ⟨hbLp, hb⟩, ?_⟩
  have := mul_mem hcY hay
  simpa [mul_assoc] using this

end DisjointnessStep

open PolarisedDeformation DworkFamily DworkFamily.QuadraticExtensionLemmas in
theorem quadraticStepKeepsDisjoint_of_quad (quad : AutomorphicTensorProduct.Quad) (fl : K.Fl) : QuadraticStepKeepsDisjoint := by
  intro L Lp Y T fL tLp gLp hT ⟨BT, hBT⟩ fY gY lY dY
  haveI : FiniteDimensional ℚ L := fL.1.fd
  haveI : FiniteDimensional ℚ Lp := tLp.1
  haveI : FiniteDimensional ℚ Y := fY
  haveI : NumberField L := {}
  obtain ⟨cmL, uL⟩ := fd_cm L fL
  have fl8 := fl.2.2.2.2.2.2.2
  obtain ⟨S, hS⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_ram Lp tLp.1
  obtain ⟨Ub, hUb⟩ := finite_places_over_finite_primes L S
  obtain ⟨Ut, hUt⟩ := finite_places_over_finite_primes L BT
  have gX : GalOver L (Lp ⊔ Y : Fld) := ⟨le_sup_of_le_right lY, fun g hg h hh => by
    obtain ⟨h1, h2⟩ := mem_Gal_sup.1 hh
    exact mem_Gal_sup.2 ⟨gLp.2 g (Gal_anti inf_le_left hg) h h1, gY.2 g (Gal_anti bot_le hg) h h2⟩⟩
  obtain ⟨L1, n1, c1, s, σ, ξ, C, ok, dX, hB, hU⟩ := quad L (Lp ⊔ Y) Ub Ut uL inferInstance gX
  have st : Step 2 L L1 := step_of_cyc C Nat.prime_two ok fL
  have f1 : Fd L1 := st.2.1
  have hk : kp L ≤ kp L1 := maximalRealSubfield_mono C.le
  have k1 : kp L1 ≤ L1 := inf_le_left
  refine ⟨L1, st, fun P hP => ?_, ⟨le_sup_right, fun g hg h hh => ?_⟩, tr_sup tLp f1.1.tr, ?_, fun P hPT => ?_,
    DisjointnessStep.disj_step dY dX⟩
  · by_cases h : Ine P ⊓ Gal (kp L1) ≤ Gal (Lp ⊔ kp L1 : Fld)
    · exact Or.inr h
    · refine Or.inl ?_
      have o : ¬ Off S P := fun o => h fun g hg => mem_Gal_sup.2 ⟨hS P hP o hg.1, hg.2⟩
      have e := ((fl8 L P hP fL).2 L1 C.le).2
      exact (ke.spl_iff L1 P hP).2 ((hB _ (hUb P hP o)).2 (pt L1 P hP).v e)
  · obtain ⟨h1, h2⟩ := mem_Gal_sup.1 hh
    exact mem_Gal_sup.2 ⟨gLp.2 g (Gal_anti hk hg) h h1, mul_mem (mul_mem hg h2) (inv_mem hg)⟩
  · rw [sup_assoc, sup_eq_right.2 k1]
  · have hP := hT P hPT
    have := ((fl8 L P hP fL).2 L1 C.le).1.1 (hU _ (hUt P hP (hBT P hPT))) 1 (one_mem _)
    simpa using this

end DworkFamily.F
end
end
