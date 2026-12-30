import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ResidueFormula.GaussLemma
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.CyclicGroupDefs
import Gln.ArtinConjecture.AllFields.Chains.CapProduct
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.Zeta.ResidueFormula
open Ch Finset
open ArtinSoluble.Z.K (cob_sum cob_mul cob_smul map_cob cob_congr)
variable {G Y R Γ I A : Type} [CommRing R] [AddCommGroup G] [AddCommGroup Y] [Fintype Y] {p q g : ℕ} [NeZero q] [Group Γ] [AddCommGroup A]
  [Module (Cyc R q) A]

variable (R) in
def gr (i : ZMod q) : Cyc R q := MonoidAlgebra.of R _ (.ofAdd i)

theorem gr_add (i j : ZMod q) : gr R (i + j) = gr R i * gr R j := map_mul (MonoidAlgebra.of R _) (Multiplicative.ofAdd i) (.ofAdd j)
@[simp] theorem aug_gr (i : ZMod q) : Cyc.aug R q (gr R i) = 1 := by simp [Cyc.aug, gr]

open Polynomial in
theorem per_one [Fact p.Prime] (ρ : ZMod p →+* R) {e} (hq : q = p ^ e) : per R q 1 = ∑ i, gr R i := by
  have : (X - 1 : (ZMod p)[X]) ^ (q - 1) = ∑ i ∈ range q, X ^ i := mul_right_cancel₀ (X_sub_C_ne_zero 1) (by
    rw [C_1, geom_sum_mul, pow_sub_one_mul (NeZero.ne q), hq, sub_pow_char_pow, one_pow])
  have := congrArg (eval₂RingHom ((algebraMap R (Cyc R q)).comp ρ) (gr R 1)) this
  simp only [map_pow, map_sub, map_one, map_sum] at this
  simp only [coe_eval₂RingHom, eval₂_X] at this
  refine this.trans (sum_nbij' (↑) ZMod.val (by simp) (by simp [ZMod.val_lt]) (fun i h => ZMod.val_cast_of_lt (by simpa using h)) (by simp) fun i _ => ?_)
  rw [gr, ← map_pow, ← ofAdd_nsmul]; simp [gr]

variable (R q) in
theorem exists_coeff : ∃ l : Cyc R q →ₗ[R] R, ∀ z, l ((∑ i, gr R i) * z) = Cyc.aug R q z := by
  let b := MonoidAlgebra.basis (Multiplicative (ZMod q)) R
  have hb i : gr R i = b (.ofAdd i) := by simp [b, gr]
  refine ⟨b.coord 1, LinearMap.congr_fun (f := b.coord 1 ∘ₗ .mulLeft R _) (g := (Cyc.aug R q).toLinearMap) (b.ext fun j => ?_)⟩
  rw [← ofAdd_toAdd j, ← hb]
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, aug_gr, sum_mul, ← gr_add]
  rw [show ∑ i, gr R (i + j.toAdd) = ∑ i, gr R i from Equiv.sum_comp (Equiv.addRight j.toAdd) (gr R)]
  simp [hb, Finsupp.single_apply]

variable {Φ : Sys (Cyc R q) Γ I A}

structure Gen (x : Φ.Ch) where
  ι : Type
  [fin : Fintype ι]
  s : ι → List I
  a : ι → A
  mem : ∀ j, a j ∈ Φ.sub (s j)
  eq : x = ∑ j, Φ.of (s j) (a j)

attribute [instance] Gen.fin

theorem nonempty_gen (x : Φ.Ch) : Nonempty (Gen x) := by
  induction x using Sys.Ch.ind with
  | of s a m => exact ⟨⟨Unit, fun _ => s, fun _ => a, fun _ => m, by simp⟩⟩
  | add x y a b =>
    obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
    exact ⟨⟨a.ι ⊕ b.ι, Sum.elim a.s b.s, Sum.elim a.a b.a, by simp [a.mem, b.mem], by simp [← a.eq, ← b.eq]⟩⟩

def gen (x : Φ.Ch) : Gen x := (nonempty_gen x).some

theorem map_gen {M F : Type} [AddCommGroup M] [FunLike F Φ.Ch M] [AddMonoidHomClass F Φ.Ch M] (f : F) (x : Φ.Ch) :
    f x = ∑ j, f (Φ.of ((gen x).s j) ((gen x).a j)) := (congrArg f (gen x).eq).trans (map_sum ..)

variable (un : Γ → G) (fr : I → G) (t : G →+ ZMod q) (κ : G →+ Y)

def cupProductEvaluation₂ (x : Φ.Ch) (g : ℕ) (c : List I → A → Cyc R q) : (List G → R) →ₗ[R] Cyc R q :=
  ∑ j, (LinearMap.proj ((((gen x).s j).take (((gen x).s j).length - g)).map fr) : (List G → R) →ₗ[R] R).smulRight
    (c (((gen x).s j).drop (((gen x).s j).length - (g + 1))) ((gen x).a j))

def cp (g : ℕ) (c : List I → A → Cyc R q) (θ : List G → R) (s : List I) (a : A) : Cyc R q :=
  θ ((s.take (s.length - g)).map fr) • c (s.drop (s.length - (g + 1))) a

theorem cupProductEvaluation_apply (x : Φ.Ch) (c θ) : cupProductEvaluation₂ fr x g c θ = ∑ j, cp fr g c θ ((gen x).s j) ((gen x).a j) := LinearMap.sum_apply ..

theorem evl_congr_of_eq_on_sub (v : Φ.Valid) (x : Φ.Ch) {c c'} {θ : List G → R} (n : θ [] = 0) (h : ∀ s, s.length = g + 1 → ∀ a ∈ Φ.sub s, c s a = c' s a) :
    cupProductEvaluation₂ fr x g c θ = cupProductEvaluation₂ fr x g c' θ := by
  simp only [cupProductEvaluation_apply, cp]
  refine sum_congr rfl fun j _ => ?_
  obtain e | ⟨-, l⟩ := CapAux.faces g ((gen x).s j)
  · rw [e]; simp [n]
  · rw [h _ l _ (v.sub_anti (List.ne_nil_of_length_eq_add_one l) (List.drop_subset _ _) ((gen x).mem j))]

theorem evl_eq_zero (v : Φ.Valid) (x : Φ.Ch) {c} {θ : List G → R} (n : θ [] = 0) (h : ∀ s, ∀ a ∈ Φ.sub s, c s a = 0) : cupProductEvaluation₂ fr x g c θ = 0 :=
  (evl_congr_of_eq_on_sub fr v x (c' := 0) n fun s _ => h s).trans (by simp [cupProductEvaluation_apply, cp])

def sg (θ : List G → R) (s : List G) : R := (-1 : ℤ) ^ s.length • θ s

theorem cochainSign_cochainSign (θ : List G → R) : sg (sg θ) = θ := funext fun s => by simp only [sg, smul_smul, ← mul_pow]; simp

variable {κ} in
theorem IsInvariantCocycle.sg {f : Y → List G → R} (h : IsInvariantCocycle κ f) : IsInvariantCocycle κ fun y => sg (f y) := by
  refine ⟨⟨by simp [ResidueFormula.sg, h.nil], by simp [ResidueFormula.sg, h.inv]⟩, fun y => funext fun s => ?_⟩
  rw [cob_congr (c' := fun t => (-1 : ℤ) ^ (s.length - 1) • f y t) fun t _ l => by rw [← l]; rfl, cob_smul, h.closed]; simp

theorem coboundary_cupProduct₂ (c : List I → A → Cyc R q) {θ : List G → R} (n : θ [] = 0) (s a) :
    cob (cp fr g c θ · a) s = cp fr g c (cob θ) s a - cp fr (g + 1) (fun s a => cob (c · a) s) (sg θ) s a := by
  refine (CapAux.leibniz g (fun u v => θ (u.map fr) • c v a) (by simp [n]) s).trans (congrArg₂ _ ?_ ?_)
  · rw [cp, ArtinSoluble.Z.K.cob_map]; exact (map_cob (LinearMap.toSpanSingleton R _ _) _ _).symm
  · rw [cob_smul, cp, sg, smul_assoc, List.length_map, List.length_take_of_le (by omega)]

variable (Φ) in
def IsFam (g : ℕ) (c : Y → List I → A → Cyc R q) : Prop := ∀ y s γ r a b x, Φ.Comb s γ r a b x → s.length = g + 1 →
  c (κ (un γ) + y) (s.map (Φ.act γ)) x = gr R (t (un γ)) * (r * c y s a + c y s b)

def pr (g : ℕ) (c : Y → List I → A → Cyc R q) (f : Y × ZMod q → List G → R) (s : List I) (a : A) : Cyc R q :=
  ∑ z, gr R (-z.2) * cp fr g (c z.1) (f z) s a

def prv (x : Φ.Ch) (g : ℕ) (c : Y → List I → A → Cyc R q) (f : Y × ZMod q → List G → R) : Cyc R q :=
  ∑ z, gr R (-z.2) * cupProductEvaluation₂ fr x g (c z.1) (f z)

theorem prv_eq_sum (x : Φ.Ch) (c) (f : Y × ZMod q → _) : prv fr x g c f = ∑ j, pr fr g c f ((gen x).s j) ((gen x).a j) := by
  simp only [prv, pr, cupProductEvaluation_apply, mul_sum]; exact sum_comm

variable {un fr t κ} {c : Y → List I → A → Cyc R q} {f : Y × ZMod q → List G → R}

theorem prv_eq_zero (v : Φ.Valid) (x : Φ.Ch) (n : ∀ z, f z [] = 0) (h : ∀ y s, ∀ a ∈ Φ.sub s, c y s a = 0) : prv fr x g c f = 0 :=
  sum_eq_zero fun z _ => by rw [evl_eq_zero fr v x (n z) (h z.1), mul_zero]

namespace IsFam
variable (h : IsFam Φ un t κ g c) (v : Φ.Valid) (e : ∀ γ i, fr (Φ.act γ i) = un γ + fr i) (hf : IsC (κ.prod t) f)
include h v e hf

theorem isCo : Φ.IsCo (pr fr g c f) := by
  refine .of_comb v (by simp [pr, cp, hf.nil]) fun s _ γ r a b x k => ?_
  rw [pr, ← Equiv.sum_comp (Equiv.addLeft (κ.prod t (un γ))), pr, pr, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  have (u : List I) : (u.map (Φ.act γ)).map fr = (u.map fr).map (un γ + ·) := by simp [e]
  simp only [cp, List.length_map, ← List.map_take, ← List.map_drop, this, Equiv.coe_addLeft, hf.inv]
  obtain e | ⟨-, l⟩ := CapAux.faces g s
  · rw [e]; simp [hf.nil]
  simp only [Prod.fst_add, Prod.snd_add, AddMonoidHom.prod_apply]
  rw [h _ _ _ _ _ _ _ (k.mono v (List.ne_nil_of_length_eq_add_one l) (List.drop_subset _ _)) l,
    show -z.2 = -(t (un γ) + z.2) + t (un γ) by ring, gr_add, smul_eq_mul]
  simp only [Algebra.smul_def]; ring

theorem desc (x : Φ.Ch) : Φ.desc (pr fr g c f) x = prv fr x g c f := by
  rw [map_gen, prv_eq_sum]; exact sum_congr rfl fun j _ => (h.isCo v e hf).desc_of ((gen x).mem j)

theorem desc_d (x : Φ.Ch) : Φ.desc (pr fr g c f) (d x) =
    prv fr x g c (fun z => cob (f z)) - prv fr x (g + 1) (fun y s a => cob (c y · a) s) fun z => sg (f z) := by
  rw [map_gen (d : Φ.Ch →+ _), map_sum, prv_eq_sum, prv_eq_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [(h.isCo v e hf).desc_d v ((gen x).mem j)]
  simp only [pr, cob_sum, cob_mul, coboundary_cupProduct₂ fr _ (hf.nil _), mul_sub, sum_sub_distrib]

theorem desc_d' (cl : ∀ y s, ∀ a ∈ Φ.sub s, cob (c y · a) s = 0) (x : Φ.Ch) : Φ.desc (pr fr g c f) (d x) = prv fr x g c fun z => cob (f z) := by
  rw [h.desc_d v e hf, prv_eq_zero (g := g + 1) v x (by simp [sg, hf.nil]) cl, sub_zero]

end IsFam

theorem exists_residue {Φ₁ Φ₀ : Sys (Cyc R q) Γ I A} (v : Φ.Valid) (v₁ : Φ₁.Valid) (v₀ : Φ₀.Valid) (i₁ : Φ₁.IsMap Φ id id id) (i₀ : Φ₀.IsMap Φ id id id)
    (e : ∀ γ i, fr (Φ.act γ i) = un γ + fr i) {x w : Φ.Ch} {y₁ : Φ₁.Ch} {y₀ : Φ₀.Ch} (cy : d y₀ = 0)
    (eq : Φ₁.map Φ id id y₁ - Φ₀.map Φ id id y₀ = (∑ i : ZMod q, gr R i) • x + d w) {c₀ b}
    (hc : IsFam Φ un t κ (g + 1) c) (cl : ∀ y s, ∀ a ∈ Φ.sub s, cob (c y · a) s = 0) (z₁ : ∀ y s, ∀ a ∈ Φ₁.sub s, c y s a = 0)
    (h₀ : IsFam Φ₀ un t (0 : G →+ Unit) (g + 1) fun _ => c₀) (cl₀ : ∀ s, ∀ a ∈ Φ₀.sub s, cob (c₀ · a) s = 0)
    (hb : IsFam Φ₀ un t κ g b) (db : ∀ y s, s.length = g + 2 → ∀ a ∈ Φ₀.sub s, cob (b y · a) s = c y s a - c₀ s a) :
    ∃ L Z, Residue (R := R) t κ L Z ∧ ∀ θ, L (fun _ => θ) = ∑ y, Cyc.aug R q (cupProductEvaluation₂ fr x (g + 1) (c y) θ) ∧
      Z (fun _ => θ) = -Cyc.aug R q (cupProductEvaluation₂ fr y₀ (g + 1) c₀ θ) := by
  obtain ⟨l, hl⟩ := exists_coeff R q
  have e₀ γ i : fr (Φ₀.act γ i) = un γ + fr i := (congrArg fr (i₀.act γ i)).trans (e γ i)
  obtain ⟨L, hL⟩ : ∃ L : (Y → List G → R) →ₗ[R] R, ∀ f, L f = ∑ y, Cyc.aug R q (cupProductEvaluation₂ fr x (g + 1) (c y) (f y)) :=
    ⟨∑ y, (Cyc.aug R q).toLinearMap ∘ₗ cupProductEvaluation₂ fr x (g + 1) (c y) ∘ₗ .proj y, by simp⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : (ZMod q → List G → R) →ₗ[R] R, ∀ f, Z f = -l (∑ i, gr R (-i) * cupProductEvaluation₂ fr y₀ (g + 1) c₀ (f i)) :=
    ⟨-∑ i : ZMod q, l ∘ₗ .mulLeft R (gr R (-i)) ∘ₗ cupProductEvaluation₂ fr y₀ (g + 1) c₀ ∘ₗ .proj i, by simp⟩
  refine ⟨L, Z, ⟨?_, fun f hf => ?_⟩, fun θ => ⟨hL _, ?_⟩⟩
  · rintro f ⟨k, hk, dk⟩
    have := h₀.desc_d' v₀ e₀ (f := fun z => k z.2) ⟨fun _ => hk.nil _, fun g z => hk.inv g z.2⟩ (fun _ => cl₀) y₀
    simp only [cy, map_zero, prv, dk, Fintype.sum_prod_type, Fintype.sum_unique] at this
    rw [hZ, ← this]; simp
  · have inc {Ψ : Sys (Cyc R q) Γ I A} (i : Ψ.IsMap Φ id id id) (y : Ψ.Ch) : Φ.desc (pr fr (g + 1) c f) (Ψ.map Φ id id y) = prv fr y (g + 1) c f := by
      rw [map_gen (Ψ.map Φ id id), map_sum, prv_eq_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases n : (gen y).s j = []
      · simp [n, (hc.isCo v e hf.1).nil]
      · rw [i.map_of ((gen y).mem j), (hc.isCo v e hf.1).desc_of (i.sub _ n _ ((gen y).mem j))]; simp
    have k1 := congrArg (Φ.desc (pr fr (g + 1) c f)) eq
    have z {Ψ : Sys (Cyc R q) Γ I A} (y : Ψ.Ch) (g) (c : Y → _) : prv fr y g c (fun _ => 0) = 0 := by simp [prv]
    simp only [map_sub, map_add, map_smul, inc i₁, inc i₀, hc.desc_d' v e hf.1 cl, hf.closed, z, prv_eq_zero v₁ y₁ hf.nil z₁, add_zero, zero_sub] at k1
    have k2 := hb.desc_d v₀ e₀ hf.sg.1 y₀
    simp only [cy, map_zero, hf.sg.closed, z, cochainSign_cochainSign, zero_sub, zero_eq_neg] at k2
    have k3 : prv fr y₀ (g + 1) c f = prv fr y₀ (g + 1) (fun _ => c₀) f := by
      rw [← sub_eq_zero, ← k2, prv, prv, prv, ← sum_sub_distrib]
      refine sum_congr rfl fun z _ => ?_
      rw [evl_congr_of_eq_on_sub fr v₀ y₀ (hf.nil z) (db z.1)]
      simp only [cupProductEvaluation_apply, cp, smul_sub, sum_sub_distrib, mul_sub]
    have k4 := congrArg l k1
    rw [smul_eq_mul, hl, hc.desc v e hf.1, k3, prv, prv, Fintype.sum_prod_type_right, Fintype.sum_prod_type] at k4
    simpa only [hL, hZ, map_sum, mul_sum, map_neg, map_mul, aug_gr, one_mul] using k4.symm
  · rw [hZ, ← sum_mul, ← hl, ← Equiv.sum_comp (Equiv.neg _) (gr R)]; rfl

end ArtinAllFields.Zeta.ResidueFormula
