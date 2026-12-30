import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.FormalSecant.Tripod
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
variable {κ : Type} [Field κ] {k : ℕ} (P : Pair κ k)

theorem Tripod.Covers.flat {Z : Tripod κ} {G} (pos : 0 < k) (nat : P.Nat (fun _ x => (P.co x).Crit k 0) G) (h : Z.Covers P G) : P.Flat G :=
  Form.flat_of_covers pos nat h

structure Pair.Ratios (G : Fin 2 → ∀ S, P.X S → S) (Γ : ∀ S, P.X S → S) : Prop where
  nat : ∀ i, P.Nat (fun _ x => (P.co x).Crit k i) (G i)
  nat_Γ : P.Nat P.Par Γ
  Γ_act : ∀ S ζ x, IsNilpotent ζ → P.Par S x → Γ S (P.act ζ x) = Γ S x
  ind : ∀ i S x, P.Par S x → (P.co x).Crit k i → G i S x = Γ S x
  ord : ∀ S (x : P.X S) t y, P.co x = .corner t y → G 1 S x = G 0 S x
  swap : ∀ S (x : P.X S) t ζ y, IsNilpotent ζ → P.co x = .secant k t ζ y → G 1 S (P.act ζ x) = G 0 S x

def Pair.Far (Γ : ∀ S, P.X S → S) : Prop := ∀ S (x : P.X S) w, P.Par S x → P.co x = ⟨0, !![0, 0; 0, w], 0⟩ → Γ S x = 0

variable {P} {G : Fin 2 → ∀ S, P.X S → S} {Γ : ∀ S, P.X S → S} (h : P.Ratios G Γ) (pos : 0 < k)

namespace Form
open MvPolynomial Gal
variable {S R : ArtinLocalAlgebra κ}
def leg (i : Fin 2) (w y : S) : Mat 1 S := !![if i = 0 then w else 0, y; 0, if i = 0 then 0 else w]
def crit (k : ℕ) (i : Fin 2) (t w y μ : S) : TwoLegCoordinates S := ⟨t, leg i w y, leg i (w ^ k) μ⟩
theorem leg_map (f : S →ₐ[κ] R) (i w y) : (leg i w y).map f = leg i (f w) (f y) := by simp [leg, map_two, apply_ite f]
theorem crit_crit (i) (t w y μ : S) : (crit k i t w y μ).Crit k i := by fin_cases i <;> exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
theorem Bd.rel {i} {t w y μ : S} (b : Bd k k (crit k i t w y μ)) :
    w ^ k * w = 0 ∧ μ * μ = 0 ∧ y ^ k * y = 0 ∧ w ^ k * y = 0 ∧ w ^ k * μ = 0 ∧ μ * w = 0 ∧ μ * y = 0 := by
  have := And.intro (b.TT i i i i) <| And.intro (b.mm 0 1 0 1) <| And.intro (b.TT 0 1 0 1) <| And.intro (b.TT i i 0 1) <|
    And.intro (b.mm i i 0 1) <| And.intro (b.mT 0 1 i i) (b.mT 0 1 0 1)
  fin_cases i <;> exact this

include pos
theorem bd_crit {i} {t z w y μ : S} (ht : t ^ (k + 1) = 0) (hz : z ^ (k + 1) = 0) (hw : z ∣ w) (hy : z ∣ y) (hμ : z ^ k ∣ μ) :
    Bd k k (crit k i t w y μ) := by
  refine .of_dvd pos ht z hz ?_ ?_ <;> fin_cases i <;> simp [crit, leg, Fin.forall_fin_two, hw, hy, hμ, pow_dvd_pow_of_dvd]

include h
theorem expansion {σ : Sec P k} (par : σ.Par) (i) : ∃ α β : MvPolynomial (Fin 5) κ, ∀ {S : ArtinLocalAlgebra κ} {t ζ w y μ : S}, ζ ^ (k + 1) = 0 →
    Bd k k (crit k i t w y μ) → G i S (σ.fr ζ (crit k i t w y μ)) - Γ S (σ.fr ζ ⟨t, leg i w y, 0⟩) =
      w ^ k * aeval ![t, ζ, 0, 0, 0] α + μ * aeval ![t, ζ, 0, 0, 0] β := by
  let c {S : ArtinLocalAlgebra κ} (v : Fin 5 → S) := crit k i (v 0) (v 2) (v 3) (v 4)
  let d {S : ArtinLocalAlgebra κ} (v : Fin 5 → S) : TwoLegCoordinates S := ⟨v 0, leg i (v 2) (v 3), 0⟩
  let C (S : ArtinLocalAlgebra κ) (v : Fin 5 → S) := v 1 ^ (k + 1) = 0 ∧ Bd k k (c v)
  have cm {S R : ArtinLocalAlgebra κ} (f : S →ₐ[κ] R) (v) : (c v).map f = c (f ∘ v) := by simp [c, crit, TwoLegCoordinates.map, leg_map]
  have dm {S R : ArtinLocalAlgebra κ} (f : S →ₐ[κ] R) (v) : (d v).map f = d (f ∘ v) := by simp [d, TwoLegCoordinates.map, leg_map]
  have pa {S v} (b : C S v) : P.Par S (σ.fr (v 1) (d v)) := P.par_act _ _ _ ⟨_, b.1⟩ (par _ _ (b.2.drop.act _) (turn_zero _ _))
  have cr {S v} (b : C S v) : (P.co (σ.fr (v 1) (c v))).Crit k i := by rw [σ.co_fr ⟨_, b.1⟩ b.2]; apply crit_crit
  obtain ⟨U, u, g⟩ := exists_generic C (k + 1) (fun S v b j => by
    fin_cases j
    exacts [b.2.t, b.1, (pow_succ _ _).trans b.2.rel.1, (pow_succ _ _).trans b.2.rel.2.2.1, pow_eq_zero_of_le (by omega) ((sq _).trans b.2.rel.2.1)])
    (base κ) 0 ⟨by simp, by apply bd_crit pos (z := 0) <;> simp⟩
  obtain ⟨α, β, H⟩ := exists_poly ⟨U, u, g, g.sep _ fun S f b => by simpa using b.1, .of_sep fun a H => g.sep a fun S f b => H S f (cm f u ▸ b.2)⟩
    (fun S v => G i S (σ.fr (v 1) (c v)) - Γ S (σ.fr (v 1) (d v)))
    (fun S R f v b => by
      rw [map_sub, ← h.nat i f _ (cr b), ← h.nat_Γ f _ (pa b), σ.map_fr f ⟨_, b.1⟩ b.2, σ.map_fr f (c := d v) ⟨_, b.1⟩ b.2.drop, cm, dm]; rfl)
    (X 2 ^ k) (X 4) fun S R f v b e e' => by
      have b' : C R (f ∘ v) := ⟨by simpa using congr(f $(b.1)), cm f v ▸ b.2.map f⟩
      simp only [map_pow, aeval_X] at e e'
      have : c (f ∘ v) = d (f ∘ v) := by simp only [c, d, crit, leg, e, e', ite_self, zero_two]
      rw [this, h.ind i _ _ (pa b') (this ▸ cr b'), sub_self]
  refine ⟨α, β, fun {S t ζ w y μ} hζ b => (H S ![t, ζ, w, y, μ] ⟨hζ, b⟩).trans ?_⟩
  rw [map_pow, aeval_X, aeval_X]
  refine congrArg₂ _ (mul_aeval α (w ^ k) _ _ ?_) (mul_aeval β μ _ _ ?_) <;> simp [Fin.forall_fin_succ, b.rel]

omit h pos in
theorem Sec.flat (σ : Sec P k) {G} (flat : P.Flat G) {t ζ y : S} (ht : t ^ 2 = 0) (hζ : ζ ^ 2 = 0) (b : Bd k k (.corner t y)) :
    G S (σ.fr ζ (.corner t y)) = G S (σ.fr 0 (.corner t y)) := by
  obtain ⟨U, u, g⟩ := exists_univ k k (fun _ c => c.T = 0) S b rfl
  obtain ⟨f, hf⟩ := g.hom _ _ b rfl
  obtain ⟨f', hf'⟩ := g.hom _ _ (b.act (-ζ)) (turn_zero _ _)
  have T : u.T = 0 := Matrix.ext fun i j => g.sep _ fun S f h => congrFun₂ h i j
  have := flat U S (σ.pt u)
  simp only [σ.co g.bd, σ.nat _ g.bd] at this
  rw [σ.fr_zero, Sec.fr, ← hf', this T _ f f' t ζ y ht hζ hf (by rw [hf', act_neg]), hf]
  refine eq_top_mono (Algebra.adjoin_le ?_) g.gen
  rintro _ ⟨_ | _ | p, rfl⟩
  exacts [Algebra.subset_adjoin (.inl rfl), by simp [vec, T], Algebra.subset_adjoin (.inr ⟨p.1, p.2, rfl⟩)]

theorem Sec.secant (flat : P.Flat (G 0)) (face : ∀ S (x : P.X S), (P.co x).t = 0 → (P.co x).Crit k 1 → G 1 S x = 0) (far : P.Far Γ)
    {σ : Sec P k} (par : σ.Par) {w : S} (hw : w ^ (k + 1) = 0) :
    G 0 S (σ.pt ⟨0, !![w, 0; 0, 0], !![w ^ k, 0; 0, 0]⟩) = Γ S (σ.pt ⟨0, !![w, 0; 0, 0], 0⟩) := by
  obtain ⟨α, β, E⟩ := expansion h pos par 0
  obtain ⟨α', β', E'⟩ := expansion h pos par 1
  have z {S : ArtinLocalAlgebra κ} : (0 : S) ^ (k + 1) = 0 := by simp
  have J {S R : ArtinLocalAlgebra κ} (j : S →ₐ[κ] R) {a n} (h : a ^ n = 0) : j a ^ n = 0 := by rw [← map_pow, h, map_zero]
  have A (S : ArtinLocalAlgebra κ) : aeval ![(0 : S), 0, 0, 0, 0] α' = 0 := cancel k fun R j y hy => by
    have b := bd_crit pos (i := 1) z hy dvd_rfl (dvd_zero _) (dvd_zero _)
    have := E' z b
    rw [σ.fr_zero, σ.fr_zero, face _ _ (by rw [σ.co b]; rfl) (by rw [σ.co b]; apply crit_crit),
      far _ (σ.pt ⟨0, leg 1 y 0, 0⟩) y (par _ _ b.drop rfl) (σ.co b.drop)] at this
    simpa [hom_aeval, comp_vec, comp_nil] using this.symm
  have B (S : ArtinLocalAlgebra κ) (t ζ : S) (ht : t ^ 2 = 0) (hζ : ζ ^ 2 = 0) : aeval ![t, ζ, 0, 0, 0] β' = aeval ![t, 0, 0, 0, 0] β := cancel k fun R j y hy => by
    have b (i) := bd_crit pos (i := i) (pow_eq_zero_of_le (by omega) (J j ht)) hy (dvd_zero _) (dvd_zero _) dvd_rfl
    have e := E z (b 0)
    have e' := E' (pow_eq_zero_of_le (by omega) (J j hζ)) (b 1)
    have c (i) : crit k i (j t) 0 0 (y ^ k) = .corner (j t) (y ^ k) := by simp [crit, leg, TwoLegCoordinates.corner, pos.ne', zero_two]
    simp only [c, leg, ite_self, zero_two, zero_pow pos.ne'] at e e' b
    have : Γ R (σ.fr (j ζ) ⟨j t, 0, 0⟩) = Γ R (σ.fr 0 ⟨j t, 0, 0⟩) := by
      rw [σ.fr_zero, Sec.fr, TwoLegCoordinates.act, turn_zero]; exact h.Γ_act _ _ _ ⟨_, J j hζ⟩ (par _ _ (b 0).drop rfl)
    rw [h.ord _ _ _ _ (σ.co_fr ⟨_, J j hζ⟩ (b 0)), σ.flat flat (J j ht) (J j hζ) (b 0), this, e] at e'
    simpa [hom_aeval, comp_vec, comp_nil] using e'.symm
  have C (S : ArtinLocalAlgebra κ) (t ζ : S) (ht : t ^ (k + 1) = 0) (hζ : ζ ^ (k + 1) = 0) :
      (t * ζ) ^ k * aeval ![t, 0, 0, 0, 0] α + (t * ζ) ^ (k - 1) * aeval ![t, 0, 0, 0, 0] β =
      (t * ζ) ^ k * aeval ![t, ζ, 0, 0, 0] α' + (t * ζ) ^ (k - 1) * aeval ![t, ζ, 0, 0, 0] β' := cancel k fun R j y hy => by
    simp only [map_add, map_mul, map_pow, hom_aeval, comp_vec, comp_nil, map_zero]
    replace ht := J j ht
    replace hζ := J j hζ
    generalize j t = t at ht
    generalize j ζ = ζ at hζ
    let c (i) := crit k i t (y * (t * ζ)) y (y ^ k * (t * ζ) ^ (k - 1))
    let d (i) : TwoLegCoordinates R := ⟨t, leg i (y * (t * ζ)) y, 0⟩
    have b (i) : Bd k k (c i) := bd_crit pos ht hy (dvd_mul_right _ _) dvd_rfl (dvd_mul_right _ _)
    have pw : (y * (t * ζ)) ^ k = y ^ k * (t * ζ) ^ (k - 1) * (t * ζ) := by rw [mul_pow, mul_assoc, pow_sub_one_mul pos.ne']
    have tu (a) : TwoLegCoordinates.turn t (-ζ) (leg 1 (a * (t * ζ)) a) = leg 0 (a * (t * ζ)) a := by simp [turn_eq, leg, mul_comm a]
    have g : G 1 R (σ.fr ζ (c 1)) = G 0 R (σ.fr 0 (c 0)) := by
      rw [σ.fr_zero, ← h.swap _ _ t ζ y ⟨_, hζ⟩ (by rw [σ.co (b 0)]; simp [c, crit, leg, TwoLegCoordinates.secant, pw])]
      simp only [Sec.fr, c, crit, TwoLegCoordinates.act, pw, tu]
    have γ : Γ R (σ.fr ζ (d 1)) = Γ R (σ.fr 0 (d 0)) := by
      rw [σ.fr_zero, ← h.Γ_act _ _ _ ⟨_, hζ⟩ (par _ (d 0) (b 0).drop rfl)]
      simp only [Sec.fr, d, TwoLegCoordinates.act, tu, turn_zero]
    linear_combination E' hζ (b 1) - E z (b 0) - g + γ
  have D : aeval ![(0 : S), 0, 0, 0, 0] α = 0 := cancel₂ k fun R j t ζ ht hζ => by
    obtain ⟨p, q, e⟩ := exists_comb (t ^ 2) (ζ ^ 2) (aeval ![t, ζ, 0, 0, 0] β' - aeval ![t, 0, 0, 0, 0] β) fun U f => by
      simpa only [map_pow, map_sub, sub_eq_zero, hom_aeval, comp_vec, comp_nil, map_zero] using B U (f t) (f ζ)
    have a : (t * ζ) ^ k * t = 0 := by linear_combination ζ ^ k * ht
    have b : (t * ζ) ^ k * ζ = 0 := by linear_combination t ^ k * hζ
    have := C R t ζ ht hζ
    rw [mul_aeval α _ _ ![0, 0, 0, 0, 0] (by simp [Fin.forall_fin_succ, a]),
      mul_aeval α' _ _ ![0, 0, 0, 0, 0] (by simp [Fin.forall_fin_succ, a, b]), A] at this
    simp only [hom_aeval, comp_vec, comp_nil, map_zero]
    rw [show k + 1 = k - 1 + 2 by omega] at ht hζ
    linear_combination this - (t * ζ) ^ (k - 1) * e + p * ζ ^ (k - 1) * ht + q * t ^ (k - 1) * hζ
  simpa [D, σ.fr_zero, sub_eq_zero, crit, leg] using E z (bd_crit pos z hw dvd_rfl (dvd_zero _) (dvd_zero _))

omit h pos in
theorem dvd_of_ker {w e : R} (gen : Algebra.adjoin κ {w, e} = ⊤) (hw : w ^ (k + 1) = 0) {f : R →ₐ[κ] S} (hf : f e = 0) (ne : f w ^ k ≠ 0)
    {a} (ha : f a = 0) : e ∣ a := by
  have all (a : R) (m : a ∈ Algebra.adjoin κ {w, e}) : ∃ (p : Polynomial κ) (c : R), a = Polynomial.aeval w p + e * c := by
    refine Algebra.adjoin_induction ?_ (fun r => ⟨.C r, 0, by simp⟩) ?_ ?_ m
    · rintro _ (rfl | rfl); exacts [⟨.X, 0, by simp⟩, ⟨0, 1, by simp⟩]
    · rintro _ _ - - ⟨p, c, rfl⟩ ⟨q, d, rfl⟩; exact ⟨p + q, c + d, by rw [map_add]; ring⟩
    · rintro _ y - - ⟨p, c, rfl⟩ ⟨q, d, hy⟩; exact ⟨p * q, c * y + Polynomial.aeval w p * d, by rw [map_mul, hy]; ring⟩
  obtain ⟨p, c, rfl⟩ := all a (gen ▸ Algebra.mem_top)
  have d : minpoly κ (f w) ∣ .X ^ (k + 1) := minpoly.dvd κ (f w) (by simpa using congr(f $hw))
  have d' : minpoly κ (f w) ∣ p := minpoly.dvd κ (f w) (by rw [Polynomial.aeval_algHom_apply]; simpa [hf] using ha)
  obtain ⟨i, -, as⟩ := (dvd_prime_pow Polynomial.prime_X (k + 1)).1 d
  obtain ⟨q, rfl⟩ := as.symm.dvd.trans d'
  have z : Polynomial.aeval (f w) (.X ^ i : Polynomial κ) = 0 := minpoly.dvd_iff.1 as.dvd
  rw [Polynomial.aeval_X_pow] at z
  have : k + 1 ≤ i := not_le.1 fun le => ne (pow_eq_zero_of_le le z)
  simp [pow_eq_zero_of_le this hw]
end Form

open Form
include h pos

theorem Pair.Ratios.secant (flat : P.Flat (G 0)) (face : ∀ S (x : P.X S), (P.co x).t = 0 → (P.co x).Crit k 1 → G 1 S x = 0)
    (far : P.Far Γ) (glue : P.Glue)
    {R S : ArtinLocalAlgebra κ} {x : P.X R} {w e : R} (gen : Algebra.adjoin κ {w, e} = ⊤) (co : P.co x = ⟨0, !![w, 0; 0, 0], !![e, 0; 0, 0]⟩)
    {f g : R →ₐ[κ] S} (onto : Function.Surjective f) (hw : g w = f w) (hf : f e = 0) (hg : g e = f w ^ k) (par : P.Par S (P.map f x)) :
    G 0 S (P.map g x) = Γ S (P.map f x) := by
  have b : Bd k k (P.co x) := ⟨by simp [co], (P.ok x).T, (P.ok x).m⟩
  have nil : w ^ (k + 1) = 0 := by simpa [co, pow_succ] using b.TT 0 0 0 0
  by_cases z : f w ^ k = 0
  · obtain rfl : g = f := AlgHom.ext_of_adjoin_eq_top gen (by rintro _ (rfl | rfl); exacts [hw, by rw [hg, z, hf]])
    exact h.ind _ _ _ par (by constructor <;> simp [P.co_map, co, hg])
  obtain ⟨σ, pa, hσ⟩ := exists_sec_glue glue x b (eq_top_mono (Algebra.adjoin_mono <| by
    rw [co]; rintro _ (rfl | rfl); exacts [⟨.inr (.inl (0, 0)), rfl⟩, ⟨.inr (.inr (0, 0)), rfl⟩]) gen) onto
    (fun a ha => Ideal.mem_of_dvd _ (dvd_of_ker gen nil hf z ha) (by simpa [co] using mem_ent (P.co x).m 0 0)) par
  rw [← σ.fix b hσ f, ← σ.fix b hσ g]
  simpa [P.co_map, co, TwoLegCoordinates.map, map_two, hw, hf, hg, zero_two] using Sec.secant h pos flat face far pa (w := f w) (by simpa using congr(f $nil))

theorem Pair.Ratios.good (flat : P.Flat (G 0)) (face : ∀ i S (x : P.X S), (P.co x).t = 0 → (P.co x).Crit k i → G i S x = 0)
    (far : P.Far Γ) {S : ArtinLocalAlgebra κ} {x : P.X S} {w : S} (gen : Algebra.adjoin κ {w} = ⊤) (co : P.co x = ⟨0, !![w, 0; 0, 0], 0⟩) (par : P.Par S x) :
    Γ S x = 0 := by
  have b : Bd k k (P.co x) := ⟨by simp [co], (P.ok x).T, (P.ok x).m⟩
  have nil : w ^ (k + 1) = 0 := by simpa [co, pow_succ] using b.TT 0 0 0 0
  obtain ⟨σ, pa, hσ⟩ := exists_sec_par x b (eq_top_mono (Algebra.adjoin_mono <| by
    rw [co]; rintro _ rfl; exact ⟨.inr (.inl (0, 0)), rfl⟩) gen) par
  have e := σ.co (bd_crit pos (i := 0) (t := 0) (by simp) nil dvd_rfl (dvd_zero _) (dvd_zero _))
  rw [← hσ, co, ← Sec.secant h pos flat (face 1) far pa nil]
  exact face 0 S (σ.pt (crit k 0 0 w 0 0)) (by rw [e]; rfl) (by rw [e]; apply crit_crit)

end ArtinAllFields.EF.LocalAtP
