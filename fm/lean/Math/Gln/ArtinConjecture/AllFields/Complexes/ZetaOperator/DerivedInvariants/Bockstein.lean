import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DerivedInvariants.NormQuasiIsomorphism
noncomputable section
namespace ArtinAllFields.Zeta.DerivedInvariants
open Ch Fix
set_option backward.isDefEq.respectTransparency false
variable {A M M' T T' P : Type} [CommRing A] {q k : ℕ} {e n : ℤ} [AddCommGroup M] [DifferentialGrading M] [Module (Cyc A q) M]
  [AddCommGroup M'] [DifferentialGrading M'] [Module (Cyc A q) M'] [AddCommGroup T] [DifferentialGrading T] [Module A T] [AddCommGroup T'] [DifferentialGrading T'] [Module A T']
  [AddCommGroup P] [DifferentialGrading P] [Module A P] {red : M → T} {red' : M' → T'} {F F' : M →ₗ[Cyc A q] M'} {κ : T → T} {κ' : T' → T'}

theorem lin_sgn (h : IsDifferentialGraded A P) : Lin (.id A) 0 (sgn A P) := .of _ fun _ _ m => sgn_mem h (cast m)

section
variable {B : Type} [CommRing B] [Module B P] {ψ : B →+* Cyc A q} {τ : ℕ → P → M}
omit [Module A P]

variable (ψ e τ) in
structure IsMapZigzag : Prop where
  lin : ∀ i : ℕ, Lin ψ (e - i) (τ i)
  d : ∀ i x, d (τ i x) = per A q i • τ (i + 1) (sgn B P x) + τ i (d x)

variable [Module.Projective B P] (h : IsRed A q red) (c : IsCyc A q) (hP : IsDifferentialGraded B P)
include h c hP

theorem divide {f : P → M} (hf : Lin ψ e f) (z : ∀ x, per A q (k + 1) • f x = 0) : ∃ g : P → M, Lin ψ e g ∧ ∀ x, per A q k • g x = f (sgn B P x) := by
  have := h.proj
  obtain ⟨g, l, e⟩ := (lin_smul h.up (per A q k)).lift hP h.up h.up ψ hf fun x => per_two (A := A) k ▸ per_exact c (z x)
  exact ⟨_, l.comp (lin_sgn hP), fun _ => (e _).symm⟩

theorem IsMapZigzag.null (z : IsMapZigzag e ψ τ) (z0 : ∀ x, red (τ 0 x) = 0) (k : ℕ) :
    ∃ H : P → M, Lin ψ (e - k + 1) H ∧ ∀ x, per A q (k + 1) • (τ k x - (DifferentialGrading.d (H x) + H (DifferentialGrading.d x))) = 0 := by
  induction k with
  | zero => exact ⟨_, lin_zero, fun x => by simpa using (red_eq_zero h c).1 (z0 x)⟩
  | succ k ih =>
    obtain ⟨H, l, eq⟩ := ih
    obtain ⟨g, lg, eq⟩ := divide h c hP ((z.lin k).sub (.plus (l.left h.up) (l.right hP))) eq
    refine ⟨g, by convert lg using 1; omega, fun x => ?_⟩
    rw [per_two, smul_sub, smul_add, ← h.up.d_smul, eq, eq]
    simp only [map_sub, map_add, z.d, sgn_sgn hP, sgn_d hP, map_neg, l.neg, (z.lin k).neg, h.up.dd, hP.dd, l.zero]; abel
end

variable (h : IsRed A q red)
include h

theorem isIteratedBockstein_iff : IsIteratedBockstein A q red k κ ↔ ∃ σ : ℕ → T → M, IsMapZigzag 0 (algebraMap A (Cyc A q)) σ ∧ (∀ x, red (σ 0 x) = x) ∧ (fun x => red (σ k x)) = κ := by
  have sg (σ : T →ₛₗ[algebraMap A (Cyc A q)] M) (i) {n : ℕ} {x : T} (m : x ∈ DifferentialGrading.X n) : (-1 : ℤ) ^ n • per A q i • σ x = per A q i • σ (sgn A T x) := by
    rw [sgn_apply h.down m, map_zsmul, Int.coe_negOnePow_natCast, smul_comm]
  refine ⟨fun ⟨σ, deg, z, e, H⟩ => ⟨fun i => σ i, ⟨fun i => .of _ (by simpa using deg i), fun i => h.down.induct (fun n x m => ?_)
      fun x y a b => by simp only [map_add, a, b]; module⟩, congrFun z, e⟩,
    fun ⟨σ, z, z0, e⟩ => ⟨fun i => (z.lin i).map, fun i _ _ m => cast ((z.lin i).deg m), funext z0, e,
      fun i n x m => by rw [sg _ _ m]; exact sub_eq_of_eq_add (z.d i x)⟩⟩
  rcases lt_or_ge n 0 with l | l
  · simp [show x = 0 by simpa [h.down.neg n l] using m]
  lift n to ℕ using l
  rw [← sg _ _ m, ← H i n x m, sub_add_cancel]

variable (c : IsCyc A q)
include c

theorem red_eq {x y} (e : per A q k • (x - y) = 0) : red x = red y := by
  have := h.proj
  obtain ⟨z, e⟩ := per_exact c e
  rw [← sub_eq_zero, ← red_sub h, e, red_per h c]

theorem exists_iteratedBockstein (k : ℕ) : ∃ κ : Module.End A T, IsIteratedBockstein A q red k κ := by
  have := projective h c
  obtain ⟨s, ls, hs⟩ := (lin_red h).lift h.down h.up h.down (algebraMap A _) (e := 0) (f := id)
    ⟨fun _ _ => rfl, fun a x => congrArg (· • x) ((Cyc.aug A q).commutes a).symm, IsHom.id.deg⟩ fun x => (h.surj x).imp fun _ => Eq.symm
  obtain ⟨σ, rfl, l, z⟩ := exists_seq (fun i (σ : T → M) => Lin (algebraMap A (Cyc A q)) (0 - i) σ ∧ ∀ x, per A q (i + 1) • (d (σ x) - σ (d x)) = 0)
    (fun i σ τ => ∀ x, d (σ x) = per A q i • τ (sgn A T x) + σ (d x)) (x := s)
    ⟨by simpa using ls, fun x => (red_eq_zero h c).1 (by simp [red_sub h, ← h.hom.comm, ← hs])⟩ fun i σ ⟨l, z⟩ => by
      obtain ⟨g, lg, eq⟩ := divide h c h.down (e := 0 - (i + 1 : ℕ)) (.sub (l.left h.up) (l.right h.down)) z
      refine ⟨g, ⟨lg, fun x => ?_⟩, by simp [eq, sgn_sgn h.down]⟩
      rw [per_two, smul_sub, ← h.up.d_smul, eq, eq]
      simp [sgn_d h.down, h.up.dd, h.down.dd, l.neg, l.zero]
  exact ⟨(((lin_red h).comp (l k).1 rfl).ring (χ := .id A) (Cyc.aug A q).commutes).map, (isIteratedBockstein_iff h).2 ⟨σ, ⟨fun i => (l i).1, z⟩, fun x => (hs x).symm, rfl⟩⟩

theorem isHom_iteratedBockstein (b : IsIteratedBockstein A q red k κ) : IsHom (-k) κ := by
  obtain ⟨σ, z, -, rfl⟩ := (isIteratedBockstein_iff h).1 b
  exact ⟨Lin.deg ((lin_red h).comp (z.lin k)), fun x => by rw [h.hom.comm, z.d, h.add, red_per h c, zero_add]⟩

theorem iteratedBockstein_zigzag (b : IsIteratedBockstein A q red k κ) {x : ℕ → M} (m : ∀ i : ℕ, x i ∈ DifferentialGrading.X (n - i))
    (z : ∀ i, d (x i) = (n.negOnePow : ℤ) • per A q i • x (i + 1)) : ∃ y, κ (red (x 0)) = red (x k) + d y := by
  have := h.proj
  obtain ⟨σ, Z, z0, rfl⟩ := (isIteratedBockstein_iff h).1 b
  have dσ (i) : d (σ i (red (x 0))) = (n.negOnePow : ℤ) • per A q i • σ (i + 1) (red (x 0)) := by
    rw [Z.d, h.hom.comm, z, red_zsmul h, red_per h c, smul_zero, (Z.lin i).zero, add_zero, sgn_apply h.down (n := n) (cast (h.hom.deg (m 0))), smul_comm]
    exact congrArg _ (map_zsmul (Z.lin _).map ..)
  suffices ∀ k, ∃ y, per A q (k + 1) • (σ k (red (x 0)) - (x k + d y)) = 0 by
    obtain ⟨y, e⟩ := this k; exact ⟨red y, by rw [h.hom.comm, ← h.add]; exact red_eq h c e⟩
  refine Nat.rec ⟨0, (red_eq_zero h c).1 (by simp [red_sub h, z0])⟩ fun k ⟨y, e⟩ => ?_
  obtain ⟨w, e⟩ := per_exact c e
  refine ⟨(n.negOnePow : ℤ) • w, ?_⟩
  rw [smul_sub, smul_add, map_zsmul, smul_comm, ← h.up.d_smul, ← e, map_sub, map_add, dσ, z, h.up.dd, per_two]
  rcases Int.units_eq_one_or n.negOnePow with u | u <;> simp only [u, Units.val_neg, Units.val_one] <;> module

theorem iteratedBockstein_naturality {A' M' T' : Type} [CommRing A'] [AddCommGroup M'] [DifferentialGrading M'] [Module (Cyc A' q) M'] [AddCommGroup T'] [DifferentialGrading T'] [Module A' T']
    {red' : M' → T'} {κ' : T' → T'} (h' : IsRed A' q red') (b : IsIteratedBockstein A q red k κ) (b' : IsIteratedBockstein A' q red' k κ') {φ : A →+* A'}
    {Φ : Cyc A q →+* Cyc A' q} (hΦ : ∀ g a, Φ (.single g a) = .single g (φ a)) {F : M →ₛₗ[Φ] M'} (hF : IsHom e F) {f : T → T'}
    (eq : ∀ x, red' (F x) = f (red x)) :
    ∃ H : T →ₛₗ[φ] T', Deg (e - k + 1) H ∧ ∀ x, f (κ x) - (e.negOnePow : ℤ) ^ k • κ' (f x) = d (H x) + H (d x) := by
  have := projective h c
  have c' : IsCyc A' q := c.imp fun p a => ⟨a.1, by rw [← map_natCast φ, a.2.1, map_zero], a.2.2⟩
  obtain ⟨σ, z, z0, rfl⟩ := (isIteratedBockstein_iff h).1 b
  obtain ⟨σ', z', z0', rfl⟩ := (isIteratedBockstein_iff h').1 b'
  have lf : Lin φ e f := (descend h ((lin_red h').comp (.of F hF.deg) (add_zero e)) fun x => (eq x).symm).ring
    fun a => (congrArg (Cyc.aug A' q) (hΦ 1 a)).trans ((Cyc.aug A' q).commutes _)
  have df : ∀ x, d (f x) = f (d x) := h.surj.forall.2 fun x => by rw [h.hom.comm, ← eq, ← eq, h'.hom.comm, hF.comm]
  have pe (i) : Φ (per A q i) = per A' q i := by simp only [per, map_pow, map_sub, MonoidAlgebra.of_apply, hΦ, map_one]
  have sg (i x) : σ' i (sgn A' T' (f x)) = (e.negOnePow : ℤ) • σ' i (f (sgn A T x)) :=
    (congrArg (σ' i) (map_sgn h.down h'.down (f := lf.map.toAddMonoidHom) lf.deg x)).trans (map_zsmul (z'.lin i).map ..)
  have Z : IsMapZigzag e ((algebraMap A' (Cyc A' q)).comp φ) fun i x => F (σ i x) - (e.negOnePow : ℤ) ^ i • σ' i (f x) :=
    ⟨fun i => .sub (((Lin.of F hF.deg).comp (z.lin i) (n := e - i)).ring (hΦ 1)) (.zsmul ((z'.lin i).comp lf) _), fun i x => by
      simp only [map_sub, map_zsmul, hF.comm, z.d, z'.d, map_add, F.map_smulₛₗ, pe, df, sg]; module⟩
  obtain ⟨H, l, e⟩ := Z.null h' c' h.down (by simp [red_sub h', eq, z0, z0']) k
  have L := ((lin_red h').comp l (add_zero _)).ring (χ := φ) fun a => (Cyc.aug A' q).commutes _
  refine ⟨L.map, L.deg, fun x => ?_⟩
  have := red_eq h' c' (e x)
  rwa [red_sub h', red_zsmul h', eq, h'.add, ← h'.hom.comm] at this

theorem htpy_norm_comp_iteratedBockstein (b : IsIteratedBockstein A q red k κ) (hk : k = 1 ∨ k = 2) : Htpy A (-k) (norm A q red ∘ κ) fun x => -Fix.act k (norm A q red x) := by
  obtain ⟨σ, z, z0, rfl⟩ := (isIteratedBockstein_iff h).1 b
  have N (x) : norm A q red x = one A q 0 (per A q 1 • σ 0 x) := by rw [← norm_red h c, z0]
  have l (i) := (z.lin i).comp (lin_sgn h.down) rfl
  rcases hk with rfl | rfl
  · refine Lin.htpy (Lin.one ((lin_smul h.up (per A q 0 ^ (q - 2))).comp (l 0) rfl) 0) fun x => ?_
    rw [Function.comp_apply, norm_red h c, N, sub_neg_eq_add]
    refine funext fun k => ?_
    rcases k with _ | _ | k <;> simp [d_zero, d_succ, act_lt, act_one, h.up.d_smul, z.d, sgn_sgn h.down, sgn_d h.down, (z.lin _).neg, per_one c, mul_smul]
    have : sgn (Cyc A q) M (σ 0 x) = (1 : ℤ) • σ 0 _ := map_sgn h.down h.up (f := (z.lin 0).map.toAddMonoidHom) (z.lin 0).deg x
    rw [this, one_smul, smul_comm]
  · refine Lin.htpy (.plus (Lin.one (l 1) 0) ((z.lin 0).one 1)) fun x => ?_
    rw [Function.comp_apply, norm_red h c, N, sub_neg_eq_add]
    refine funext fun k => ?_
    rcases k with _ | _ | _ | k <;> simp [d_zero, d_succ, act_lt, act_two h.up, z.d, sgn_sgn h.down, sgn_d h.down, (z.lin _).neg]

end ArtinAllFields.Zeta.DerivedInvariants
