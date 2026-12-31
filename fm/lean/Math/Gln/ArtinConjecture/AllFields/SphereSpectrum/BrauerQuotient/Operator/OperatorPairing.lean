import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.Operator.Cellwise
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient.O
open Ch ArtinAllFields.Cx Lc Function
open Kron (IsTest IsDist)

section
variable {R Γ I J V : Type} [CommRing R] [Group Γ] [AddCommGroup V] [Module R V] {Φ : Sys R Γ I V} {Ψ : Sys R Γ J V}

variable (Φ) in
def sgn : Φ.Ch →ₗ[R] Φ.Ch := Φ.scale fun n => ((-1 : ℤ) ^ (n + 1).toNat : ℤ)

theorem sgn_deg {n} {x : Φ.Ch} (m : x ∈ DifferentialGrading.X n) : sgn Φ x = (-1 : ℤ) ^ (n + 1).toNat • x := by rw [sgn, Sys.scale_apply _ m, Int.cast_smul_eq_zsmul]
theorem sgn_of (s a) : sgn Φ (Φ.of s a) = (-1 : ℤ) ^ s.length • Φ.of s a := by rw [sgn_deg (Sys.of_mem (n := s.length - 1) (by simp))]; simp

def bd : (Φ.Ch →ₗ[R] Ψ.Ch) →+ Φ.Ch →ₗ[R] Ψ.Ch := .mk' (fun F => (Ψ.D ∘ₗ F - F ∘ₗ Φ.D) ∘ₗ sgn Φ) fun _ _ => by ext; simp; abel

theorem bd_apply (F : Φ.Ch →ₗ[R] Ψ.Ch) (x) : bd F x = d (F (sgn Φ x)) - F (d (sgn Φ x)) := rfl

theorem sgn_sgn (x) : sgn Φ (sgn Φ x) = x :=
  Sys.Ch.ind (fun s a _ => by simp [sgn_of, smul_smul, ← mul_pow]) (fun _ _ a b => by simp only [map_add, a, b]) x

theorem sgn_d (v : Φ.Valid) (x) : sgn Φ (d x) = -d (sgn Φ x) := by
  refine Sys.Ch.ind (fun s a _ => ?_) (fun _ _ a b => by simp only [map_add, a, b, neg_add]) x
  rcases s with _ | ⟨w, s⟩; simp
  rw [sgn_of, sgn_deg (v.isDifferentialGraded₂.d_mem (Sys.of_mem (n := s.length) (by simp))), map_zsmul]; simp [pow_succ]

theorem sgn_map {q π f} (h : Φ.IsMap Ψ q π f) (x) : sgn Ψ (Φ.map Ψ π f x) = Φ.map Ψ π f (sgn Φ x) :=
  Sys.Ch.ind (fun s a m => by simp [sgn_of, h.map_of m]) (fun _ _ a b => by simp only [map_add, a, b]) x

theorem map_iter {q π f p} (h : Φ.IsMap Φ q π f) (a : π^[p] = id) (b : f^[p] = id) : Φ.map Φ π f ^ p = 1 := Sys.hom_ext fun s n x m => by
  suffices (Φ.map Φ π f ^ p) (Φ.of s x) = Φ.of (s.map π^[p]) (f^[p] x) by simpa [a, b]
  clear a b
  induction p generalizing s x with
  | zero => simp
  | succ p ih => rw [pow_succ, Module.End.mul_apply, h.map_of m, ih _ (by simpa) _ (h.sub s n x m)]; simp

variable (Φ Ψ) in
def ofDeg (n : ℤ) : AddSubgroup (Φ.Ch →ₗ[R] Ψ.Ch) :=
  .ofSub {F | Deg n F} ⟨0, fun _ _ _ => zero_mem _⟩ fun _ a _ b _ _ m => add_mem (a m) (neg_mem (b m))
end

variable {p N : ℕ} [Fact p.Prime] [NeZero N] {L R W G : Type} [Field L] [NumberField L] [CommRing R] [Algebra ℤ_[p] R]
  [AddCommGroup W] [Module R W] [Group G] [MulSemiringAction G L] {Y : Side p L} {S : Set (Pl L)} {π : Submodule R (GA L N → W)} {la : (Af L)ˣ → R}
  {D D' g : ℕ} {A A' : Fam p N L G} {B B' B'' : EqKer N L R G} {σ : G} {m : Module.End R W}

variable (G Y S π) in
def strictOperators : AddSubgroup ((Src G Y S π).Ch →ₗ[R] (Tgt Y S π).Ch) :=
  .ofSub {F | ∀ φ ∈ coef S (cong p L N) π, ∀ (τ : G) (s : List (SubspaceFlagVertex L N × G)), F (Sys.of _ (s.map (·.1, τ)) φ) = F (Sys.of _ s φ)} ⟨0, fun _ _ _ _ => rfl⟩
    fun _ a _ b φ m τ s => congrArg₂ (· + -·) (a φ m τ s) (b φ m τ s)

theorem strict_eq {F φ} (st : F ∈ strictOperators G Y S π) (m : φ ∈ coef S (cong p L N) π) {s s' : List (SubspaceFlagVertex L N × G)} (e : s.map (·.1, (1 : G)) = s'.map (·.1, 1)) :
    F (Sys.of _ s φ) = F (Sys.of _ s' φ) := by rw [← st φ m 1 s, e, st φ m]

namespace Ctx
variable (h : Ctx G Y S la)
include h

theorem eqZeta_eq {f e} (hf : IsEqFund (N := N) (G := G) Y f) (he : (eqSite N R G Y S).IsCocycle (dimX L N - 1) e) :
    eqZeta Y S f e la _ = op Y S π la (dimX L N - 1) (dimX L N - 1) (fun a t => f a t) e := Sys.hom_ext fun s _ φ m => by
  rw [eqZeta, (h.lev.isCo_eqZeta h.ch hf he h.cl).desc_of m, h.op_of m (fund_mem hf) (cochain_mem he.1), eqZetaCo, Pl.pull_eq]
  exact congrArg (Pl.diag · s) (funext₂ fun u v => congrArg _ (congrArg (tits L N).sum (funext fun t =>
    Pl.sh_congr fun r _ => congrArg _ (funext fun z => smul_mod h.ch _ (by simp)))))

theorem op_right (D A) (b : B ∈ preKer Y S) (b' : B' ∈ preKer Y S) (b'' : B'' ∈ preKer Y S)
    (e : ∀ (s : List _) U, s.length = g + 1 → IsTest (eqSite N R G Y S).dom U → B'' s U = B s U + B' s U) :
    op Y S π la D g A B'' = op Y S π la D g A B + op Y S π la D g A B' := by
  rw [op, op, op, ← LinearMap.add_comp]
  refine congrArg (LinearMap.comp · _) (Sys.hom_ext fun r _ x m => ?_)
  rw [LinearMap.add_apply, Sys.cap, Sys.cap, Sys.cap, (h.isCo π g b).desc_of m, (h.isCo π g b').desc_of m, (h.isCo π g b'').desc_of m, cup, cup, cup]
  obtain z | ⟨-, l⟩ := CapAux.faces g r
  · simp only [z, List.map_nil, Sys.of_nil, add_zero]
  refine .trans (congrArg _ (funext fun a => ?_)) (((Tgt Y S π).isCo_of.lin _).add _ (h.push_mem b m _) _ (h.push_mem b' m _))
  exact (integ_congr (Ab.isSch m a) fun U t _ => e _ U (by rwa [List.length_map]) t).trans
    (integ_add_left (IsPreKer.dist b _).empty (IsPreKer.dist b' _).empty (Ab.isSch m a))

theorem op_leib (a : A ∈ preFam Y D) (a' : A' ∈ preFam Y D') (b : B ∈ preKer Y S) (o : (-1 : ℤ) ^ D' = -1 * (-1) ^ D) (e : EqGood Y (dFam A) A') (g) :
    bd (op Y S π la D g A B) = op Y S π la D' g A' B - (-1 : ℤ) ^ (D + g) • op Y S π la D (g + 1) A (dKer B) := Sys.hom_ext fun s _ φ m => by
  have up := Pl.NonClosedFamilyPullback.d_up (h.pull π) (isPre h.lev a) (isPre h.lev a') o (fun x gd t n b w => smul_mod h.ch w (by
    have := (((isPre h.lev a).per x gd).lf Cut.valid_tits).del_map (𝔉 := tits L N) (Int.castAddHom (ZMod p)) t
    have k := ArtinSoluble.Z.K.map_cob (Int.castAddHom (ZMod p)) (toInt A · t) x
    simp only [Int.coe_castAddHom, cast_toInt] at this k
    rw [← Fn.del_eq n b, ← this]; simp [k, ← e x gd, dFam, ← mul_assoc, ← mul_pow])) m
  let C (g B) := (Big G Y S π).cap (Tgt Y S π) Prod.fst g (eqPush (R := R) B)
  have cap := Sys.mem_of_deg ((Tgt Y S π).D ∘ₗ C g B - (C g B ∘ₗ Sys.D _ - (-1 : ℤ) ^ (s.length + (D + g)) • C (g + 1) (dKer B))) (S := ⊥) (fun r x k l => ?_)
    (Pl.NonClosedFamilyPullback.deg_up (h.pull π) (isPre h.lev a) (Sys.of_mem (s := s) (a := φ) (n := s.length - 1) (by simp)))
  · simp only [AddSubgroup.mem_bot, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, Sys.D_apply, sub_eq_zero, C] at cap
    simp only [bd_apply, sgn_of, map_zsmul, op, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    rw [cap, up, map_add, map_zsmul, pow_add]
    rcases neg_one_pow_eq_or ℤ s.length with e | e <;> rw [e] <;> module
  have c (r) : cob (eqPush B · x) r = eqPush (dKer B) r x := ((h.isKer b).cob_push k r).trans (by unfold Ab.pushforwardIntegral eqPush dKer; simp only [ArtinSoluble.Z.K.cob_map])
  simp only [AddSubgroup.mem_bot, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, Sys.D_apply, sub_eq_zero, C]
  rw [(h.isCap π g b).cap_d (h.pull π).valid (BorelIwasawa.valid_sys Y) k, (h.isCap π (g + 1) (dKer_mem b)).cap_of (h.pull π).valid (BorelIwasawa.valid_sys Y) k, c]
  by_cases z : r.length - (g + 1) = 0
  · simp only [z, List.take_zero, List.map_nil, Sys.of_nil, smul_zero, sub_zero]
  rw [neg_one_pow_congr (n := s.length + (D + g) + 1) (by simp only [Nat.even_iff]; omega)]; module

variable (inv : ∀ x, la (ideleMap (gal L σ) x) = la x) (mem : ∀ φ ∈ π, galFn σ m φ ∈ π)
include inv mem

theorem op_gal (a : A ∈ preFam Y D) (b : B ∈ preKer Y S) (x) : op Y S π la D g A B ((Src G Y S π).map _ (galoisActVertex σ) (galFn σ m) x) =
    Sys.map _ _ (vertexEmbeddingMap (gal L σ)) (galFn σ m) (op Y S π la D g (famAct σ A) (kerAct σ B) x) := by
  refine Sys.Ch.ind (fun s φ k => ?_) (fun _ _ a b => by simp only [map_add, a, b]) x
  have k' := h.lev.galFn_coef mem φ k
  have a' := famAct_mem h.lev σ a
  have b' := kerAct_mem h.lev σ b
  rw [(h.lev.isMap_src mem).map_of k, h.op_of k' a b, h.map_op k a' b']
  refine diag_congr _ (fun u v => ?_) s
  rw [sum_gal σ]
  exacts [congrArg _ (funext fun t => h.cell_gal mem b' (fun _ _ _ _ => rfl) (h.co_mem k a' u t) (h.co_gal k inv m (fun _ _ => rfl) u t) t v), h.cell_inv k' a b g _ _]

theorem exists_pairing (oσ : σ ^ p = 1) (om : m ^ p = 1) : ∃ c, IsPairing Y S σ (op Y S π la) bd c (ofDeg _ _) (strictOperators G Y S π) ∧ (∀ F, c 0 F = F) ∧
    ∀ j F x, Sys.map _ _ (vertexEmbeddingMap (gal L σ)) (galFn σ m) (c (j + 1) F x) = c j F (Sys.map _ _ (galoisActVertex σ) (galFn σ m) x) := by
  have hI := h.lev.isMap_src mem
  have hJ := h.lev.isMap_sys mem (.inl rfl)
  have i₁ (n) (v : SubspaceFlagVertex L N) : (vertexEmbeddingMap (gal L σ))^[n] v = vertexEmbeddingMap (gal L (σ ^ n)) v := by
    induction n generalizing v with
    | zero => simp
    | succ n ih => simp [ih, EquivariantOperator.vertexEmbeddingMap_gal_mul, pow_succ]
  have i₂ (n) (φ : GA L N → W) (a) : (galFn σ m)^[n] φ a = galFn (σ ^ n) ⇑(m ^ n) φ a := by
    induction n generalizing φ with
    | zero => simp [galFn]
    | succ n ih => simp [ih, galFn, EquivariantOperator.adelicGeneralLinearMap_galois_mul, pow_succ]
  have i₂ : (galFn (N := N) (K := L) σ m)^[p] = id := by funext φ a; simp [i₂, oσ, om, galFn]
  have pI := map_iter hI ((Prod.map_iterate (vertexEmbeddingMap (gal L σ)) (σ * ·) p).trans (funext fun _ => by simp [Prod.map, i₁, oσ])) i₂
  have pJ := map_iter hJ (funext fun _ => by simp [i₁, oσ]) i₂
  have dI := hI.isHom EquivariantOperator.valid_src EquivariantOperator.valid_src
  have dJ := hJ.isHom (BorelIwasawa.valid_sys Y) (BorelIwasawa.valid_sys Y)
  have gl {D g A B} := h.op_gal (D := D) (g := g) (A := A) (B := B) inv mem
  generalize (Tgt Y S π).map (Tgt Y S π) (vertexEmbeddingMap (gal L σ)) (galFn σ m) = J at pJ dJ gl ⊢
  obtain ⟨J', l, r, pJ', dJ'⟩ : ∃ J' : Module.End R (Tgt Y S π).Ch, J' * J = 1 ∧ J * J' = 1 ∧ J' ^ p = 1 ∧ IsHom 0 J' := by
    refine ⟨J ^ (p - 1), by rwa [pow_sub_one_mul (NeZero.ne p)], by rwa [mul_pow_sub_one (NeZero.ne p)], by rw [pow_right_comm, pJ, one_pow], ?_⟩
    induction p - 1 with
    | zero => exact ⟨fun _ _ a => by simpa using a, fun _ => rfl⟩
    | succ n ih => rw [pow_succ]; exact ih.comp dJ
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ((Src G Y S π).Ch →ₗ[R] (Tgt Y S π).Ch) →+ (Src G Y S π).Ch →ₗ[R] (Tgt Y S π).Ch,
      ∀ j F, c j F = (J' ^ j) ∘ₗ F ∘ₗ ((Src G Y S π).map (Src G Y S π) (galoisActVertex σ) (galFn σ m) ^ j) :=
    ⟨fun j => .mk' _ fun _ _ => by ext; exact map_add (J' ^ j) _ _, fun _ _ => rfl⟩
  have c0 (F) : c 0 F = F := by rw [hc]; rfl
  have c1 (j F x) : c (j + 1) F x = J' (c j F (Sys.map _ _ (galoisActVertex σ) (galFn σ m) x)) := by rw [hc, hc, pow_succ', pow_succ]; rfl
  refine ⟨c, ⟨famAct_mem h.lev, kerAct_mem h.lev, fun j i F => ?_, fun F => by rw [hc, pI, pJ']; rfl, fun j F => ?_, fun j n F k => ?_, fun j F k => ?_,
    fun g B a a' a'' e => ?_, h.op_right, fun a b g j => ?_, fun {D g n _ _} a b e i x k => ?_, fun a b sa sb φ k τ s => ?_, h.op_leib⟩, c0,
    fun j F x => by rw [c1]; exact LinearMap.congr_fun r _⟩
  · induction j with
    | zero => exact c0 _
    | succ j ih => ext x; rw [← add_assoc, c1, c1, ih]
  · induction j with
    | zero => rw [c0, c0]
    | succ j ih => ext x; rw [c1, ← ih, bd_apply, bd_apply, c1, c1, dJ'.comm, sgn_map hI, dI.comm, map_sub]
  · induction j with
    | zero => rwa [c0]
    | succ j ih => intro i x a; simpa only [c1, add_zero] using dJ'.deg (ih (dI.deg a))
  · induction j with
    | zero => rwa [c0]
    | succ j ih =>
      intro φ a τ s
      rw [c1, c1, hI.map_of a, hI.map_of a]
      exact congrArg _ (strict_eq ih (h.lev.galFn_coef mem φ a) (by simp [galoisActVertex, comp_def]))
  · rw [op, op, op, ← LinearMap.comp_add, Pl.NonClosedFamilyPullback.up_add (h.pull π) (isPre h.lev a) (isPre h.lev a') (isPre h.lev a'') fun x gd t w =>
      smul_mod h.ch w (by simp [e x gd])]
  · induction j with
    | zero => rw [c0, pow_zero, kerAct_id]; exact congrArg (op Y S π la _ g · _) (by ext; simp [famAct, List.map_id'' vertexEmbeddingMap_id])
    | succ j ih =>
      ext x
      rw [c1, ih, gl (famAct_mem h.lev _ a) (kerAct_mem h.lev _ b), ← Module.End.mul_apply, l, pow_succ, Module.End.one_apply]
      refine congrArg₂ (op Y S π la _ g · · x) ?_ ?_ <;> funext s U
      · simp only [famAct, List.map_map, comp_def, Set.image_image, EquivariantOperator.adelicGeneralLinearMap_galois_mul, EquivariantOperator.vertexEmbeddingMap_gal_mul, mul_assoc]
      · simp only [kerAct, List.map_map, Set.image_image, gal_mul, finiteAdeleEmbeddingMap_comp, Matrix.map_map, RingHom.coe_comp, mul_assoc]; rfl
  · rw [← e, sub_eq_add_neg, ← add_assoc]
    exact (h.isCap π g b).deg (h.pull π).valid (BorelIwasawa.valid_sys Y) (Pl.NonClosedFamilyPullback.deg_up (h.pull π) (isPre h.lev a) k)
  · rw [h.op_of k a b, h.op_of k a b]
    exact diag_congr _ (fun u v => by simp only [co_strict sa, cell_strict sb]) s

end Ctx
end ArtinAllFields.SphereSpectrum.BrauerQuotient.O
