import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrix
namespace ArtinAllFields.EisensteinContinuation₃.IwasawaFiniteMaps
open ArtinSoluble ArtinSoluble.CA Gal Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} (S : F.Lev) {S' : F'.Lev} {A D ι m : Type} [CommRing A] [CommRing D]
  [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]

def Triv (ρ : MatRep F.G ι D) (b : F.G → ι → D) (s : F.Prime → ι → D) (side : Bool) : Prop :=
  ∃ x, (∀ g, b g = ρ g *ᵥ x - x) ∧ ∀ v ∈ S.primes, up v = side → s v = x

def Tri (z : A →+* D) (ρ : MatRep F.G ι D) (N : Prop) (γ : S.H → D) : Prop :=
  letI := z.toAlgebra
  ∃ b c s s' e, IsArrow A S ρ b s false ∧ IsArrow A S ρ.dual c s' true ∧ IsCorner A S b c e ∧ (∀ a, γ a = triple S b c s s' e a) ∧
    (N → ¬ Triv S ρ b s false ∧ ¬ Triv S ρ.dual c s' true)

variable {S} {z : A →+* D} {N : Prop} {γ : S.H → D}

section
variable {ρ ρ' : MatRep F.G ι D}

theorem arrow_conj [Algebra A D] {b s side} (h : IsArrow A S ρ b s side) (Q : Matrix ι ι D) (e : ∀ g, Q * ρ g = ρ' g * Q) :
    IsArrow A S ρ' (fun g => Q *ᵥ b g) (fun v => Q *ᵥ s v) side :=
  ⟨IsContCocycle.map h.mem (Q.mulVecLin.restrictScalars A) fun g x => by simp [e],
    fun v hv u g hg => by simp [h.split v hv u g hg, mulVec_sub, e]⟩

theorem Tri.conj (t : Tri S z ρ N γ) (Q Q' : Matrix ι ι D) (inv : Q' * Q = 1) (e : ∀ g, ρ' g = Q * ρ g * Q') : Tri S z ρ' False γ := by
  let _ := z.toAlgebra
  obtain ⟨b, c, s, s', f, hb, hc, he, t, -⟩ := t
  have dot (x y : ι → D) : (Q'ᵀ *ᵥ y) ⬝ᵥ (Q *ᵥ x) = y ⬝ᵥ x := by
    rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, inv, one_mulVec]
  exact ⟨_, _, _, _, f, arrow_conj hb Q fun g => by simp [e, mul_assoc, inv],
    arrow_conj hc Q'ᵀ fun g => by simp only [MatRep.dual_apply, ← transpose_mul, e, ← mul_assoc, inv, one_mul],
    ⟨by simpa only [dot] using he.mul, he.cont, he.unr⟩, by simpa only [triple, thetaAt, dot] using t, nofun⟩

variable [IsCNL A]

theorem Tri.pull (t : Tri S z ρ N γ) (k : 𝔾 p) (hk : ∀ x ∈ F'.G, k * x * k⁻¹ ∈ F.G) (π : F'.G →* F.G) (hπ : ∀ x, (π x : 𝔾 p) = k * x * k⁻¹)
    (hS : ∀ w, w ∈ S' ↔ k • w ∈ S) (hE : k ∈ E.E) (hρ : letI := z.toAlgebra; ρ.IsRep A S.set)
    (gen : N → ∀ w ∈ pPlaces p, ∀ g : F.G, ∃ (x : _) (d : F.G), ↑d ∈ w.D ∧ g = π x * d) :
    Tri S' z (ρ.comp π) N fun a => γ (S'.levelConjugationHom S k hk a) := by
  let _ := z.toAlgebra
  obtain ⟨b, c, s, s', e, hb, hc, he, t, ne⟩ := t
  have (v : F'.Prime) : ∃ h : F.G, (h : 𝔾 p) • (F.prime (k • v.place)).place = k • v.place :=
    ⟨⟨_, inv_mem (F.mover_mem _)⟩, inv_smul_eq_iff.2 (F.mover_smul _).symm⟩
  choose h hh using this
  obtain ⟨hb', hc', he', t'⟩ := Mx.pull hρ hb hc he k hk π hπ hS hE h hh
  refine ⟨_, _, _, _, _, hb', hc', he', fun a => (t _).trans (t' a).symm, fun n => ?_⟩
  have onto (v) (hv : v ∈ S.primes) : ∃ v' ∈ S'.primes, up v' = up v ∧ F.prime (k • v'.place) = v := by
    refine ⟨F'.prime (k⁻¹ • v.place), by rwa [S'.prime_mem_primes, hS, smul_inv_smul, ← S.mem_primes], ?_, ?_⟩
    · have st := (E.isPrimeSet_P le_rfl).stable
      rw [Bool.eq_iff_iff, Mx.up_prime]
      simp only [up, decide_eq_true_eq]
      exact ⟨fun a => by simpa using st k hE _ a, st _ (inv_mem hE) _⟩
    · rw [← F'.mover_smul, ← mul_smul, ← mul_smul, F.prime_smul (hk _ (F'.mover_mem _)), F.prime_place]
  suffices key : ∀ {ρ : MatRep F.G ι D} {b s side}, IsArrow A S ρ b s side → ∀ x, (∀ g, b (π g) = ρ (π g) *ᵥ x - x) →
      (∀ v ∈ S'.primes, up v = side → ρ (h v) *ᵥ s (F.prime (k • v.place)) - b (h v) = x) → Triv S ρ b s side from
    ⟨fun ⟨x, a, b⟩ => (ne n).1 (key hb x a b), fun ⟨x, a, b⟩ => (ne n).2 (key hc x (by simpa using a) b)⟩
  intro ρ b s side hb x h1 h2
  obtain ⟨w, hw, u⟩ : ∃ w ∈ pPlaces p, up (F.prime w) = side := by
    cases side
    · exact E.nonempty_Pbar.imp fun w a => ⟨a.1, Bool.eq_false_iff.2 (mt Mx.up_prime.1 a.2)⟩
    · exact E.P_nonempty.imp fun w a => ⟨E.P_subset a, Mx.up_prime.2 a⟩
  have mem := S.prime_mem_primes.2 (S.isLevel.2 hw)
  obtain ⟨v, hv, u', e⟩ := onto _ mem
  have all (g) : b g = ρ g *ᵥ x - x := by
    obtain ⟨a, -, ha⟩ := F.prime_eq_iff.1 e
    obtain ⟨y, d, hd, rfl⟩ := gen n (k • v.place) (ha ▸ Place.smul_mem_pPlaces.2 hw) g
    have := IsContCocycle.trivial_smul (z := (F.prime (k • v.place)).place) hb.mem
      (hb.split (F.prime (k • v.place)) (e.symm ▸ mem) (e.symm ▸ u)) (h v) d (by rw [Subgroup.smul_def (h v), hh]; exact hd)
    simp only [MatRep.lin_apply, h2 v hv (u'.trans u)] at this
    simp [Mx.col_mul hb, this, h1, mulVec_sub]
  refine ⟨x, all, fun v₀ hv₀ u => ?_⟩
  obtain ⟨v, hv, u', rfl⟩ := onto _ hv₀
  exact mulVec_injective_of_isUnit ((Group.isUnit (h v)).map ρ) (by linear_combination h2 v hv (u'.trans u) + all (h v))
end

variable {ρ : MatRep F.G ι A} {B B' : Matrix m m A} {u u' : F.G → Matrix ι m A} {s s' : F.Prime → Matrix ι m A}

variable (S ρ B u s) in
def IsVec [Algebra A D] (side : Bool) (b : F.G → ι → D) (t : F.Prime → ι → D) (x : m → D) : Prop :=
  mvec B x = 0 ∧ ∃ y, (∀ g, b g = mvec (u g) x + (ρ.base D g *ᵥ y - y)) ∧ ∀ v ∈ S.primes, up v = side → t v = mvec (s v) x + y

omit [DecidableEq m] in
theorem exists_vec [Algebra A D] {side} (h : ArrowsBy S ρ side B u s) {b t} (hb : IsArrow A S (ρ.base D) b t side) :
    ∃ x, IsVec S ρ B u s side b t x ∧ (x = 0 ↔ Triv S (ρ.base D) b t side) := by
  obtain ⟨⟨x, y⟩, ⟨a, b⟩, un⟩ := (h D).2 b t hb
  have z {l : Type} (M : Matrix l m A) : mvec M (0 : m → D) = 0 := (matVecLin D M).map_zero
  exact ⟨x, ⟨a, y, b⟩, fun e => ⟨y, by simpa only [e, z, zero_add] using b⟩,
    fun ⟨y', e⟩ => (congrArg Prod.fst (un (0, y') ⟨z _, by simpa only [z, zero_add] using e⟩)).symm⟩

variable [IsCNL A] [PComplete p A] (hρ : ρ.IsRep A S.set) (hF : F.F1) (hS : S.L1) (h : ArrowsBy S ρ false B u s)
  (h' : ArrowsBy S ρ.dual true B' u' s')
include hρ hF hS h h'

theorem exists_form : ∃ P : S.H → Matrix m m A, ∀ {D : Type} [CommRing D] [Algebra A D] {b c t t' e} {x y : m → D},
    IsVec S ρ B u s false b t x → IsVec S ρ.dual B' u' s' true c t' y → IsCorner A S b c e →
    ∀ a ∈ S.U, triple S b c t t' e a = y ⬝ᵥ mvec (P a) x := by
  obtain ⟨P, H⟩ := Mx.tripleMatrix hρ hF hS h h'
  refine ⟨P, ?_⟩
  rintro D _ _ b c t t' e x y ⟨x0, x', eb, et⟩ ⟨y0, y', ec, et'⟩ he a ha
  obtain rfl := funext eb
  obtain rfl := funext ec
  have hb := (h D).1 x x0
  have hc : IsArrow A S (ρ.base D).dual _ _ _ := (h' D).1 y y0
  obtain ⟨e', he'⟩ := IsArrow.exists_corner (hρ.base D) hb hc hF hS
  refine (Mx.congr (hρ.base D) hb hc he' x' y' (fun v hv => ?_) he ha).trans (H D x y e' x0 y0 he' a ha)
  split_ifs with u
  exacts [et' v hv u, et v hv (by simpa using u)]

theorem tri_form : ∃ P : S.H → Matrix m m A, ∀ {D : Type} [CommRing D] {z : A →+* D} {N γ}, Tri S z (ρ.map z) N γ →
    ∃ x y, B.map z *ᵥ x = 0 ∧ B'.map z *ᵥ y = 0 ∧ (∀ a ∈ S.U, γ a = y ⬝ᵥ (P a).map z *ᵥ x) ∧
      (x ≠ 0 → y ≠ 0 → Tri S z (ρ.map z) True γ) := by
  obtain ⟨P, H⟩ := exists_form hρ hF hS h h'
  refine ⟨P, ?_⟩
  rintro D _ z N γ ⟨b, c, t, t', e, hb, hc, he, eq, -⟩
  let _ := z.toAlgebra
  obtain ⟨x, hx, x0⟩ := exists_vec h hb
  obtain ⟨y, hy, y0⟩ := exists_vec h' hc
  exact ⟨x, y, hx.1, hy.1, fun a ha => (eq a).trans (H hx hy he a ha),
    fun i j => ⟨b, c, t, t', e, hb, hc, he, eq, fun _ => ⟨mt x0.2 i, mt y0.2 j⟩⟩⟩

end ArtinAllFields.EisensteinContinuation₃.IwasawaFiniteMaps
