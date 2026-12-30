import Gln.ArtinConjecture.AllFields.Chains.Homotopy
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.CyclicGroupDefs
noncomputable section
namespace ArtinAllFields.Zeta.ZetaThetaLift.RankOneTorus
open Ch
open ArtinSoluble.Z.K hiding ExactAt cob
variable {R G M M' F : Type} [CommRing R] [CommGroup G] [AddCommGroup M] [Module R M] [AddCommGroup M'] (ρ : Representation R G M)

def rel : List G → Submodule R M
  | [] => ⊥
  | g :: l => rel l ⊔ LinearMap.range (ρ g - 1)

def Reg : List G → Prop
  | [] => True
  | g :: l => Reg l ∧ ∀ x, ρ g x - x ∈ rel ρ l → x ∈ rel ρ l

def tor (Φ : List G → M) : List G → List G → M
  | [] => Φ
  | g :: l => fun s => -((-1 : ℤ) ^ s.length • prism id (g * ·) (tor Φ l) s)

variable {ρ} {g : G} {l : List G} {x : M} {Φ : List G → M} {e m : ℤ}

theorem map_tor [FunLike F M M'] [AddMonoidHomClass F M M'] (f : F) (l s) : f (tor Φ l s) = tor (fun s => f (Φ s)) l s := by
  induction l generalizing s with
  | nil => rfl
  | cons g l ih => simp only [tor, map_neg, map_zsmul, map_prism, ih]

theorem mem_cons : x ∈ rel ρ (g :: l) ↔ ∃ z, x - (ρ g z - z) ∈ rel ρ l := Submodule.mem_sup.trans
  ⟨by rintro ⟨y, h, _, ⟨z, rfl⟩, rfl⟩; exact ⟨z, by simpa⟩, fun ⟨z, h⟩ => ⟨_, h, _, ⟨z, rfl⟩, by simp⟩⟩

theorem map_rel [FunLike F M M] [AddMonoidHomClass F M M] (f : F) (c : ∀ g ∈ l, ∀ x, f (ρ g x) = ρ g (f x)) (h : x ∈ rel ρ l) : f x ∈ rel ρ l := by
  induction l generalizing x with
  | nil => rw [show x = 0 from h, map_zero]; exact zero_mem _
  | cons g l ih =>
    obtain ⟨z, h⟩ := mem_cons.1 h
    exact mem_cons.2 ⟨f z, by simpa [c g] using ih (fun g a => c g (.tail _ a)) h⟩

theorem kill_rel [FunLike F M M'] [AddMonoidHomClass F M M'] (f : F) (c : ∀ g ∈ l, ∀ x, f (ρ g x) = f x) (h : x ∈ rel ρ l) : f x = 0 := by
  induction l generalizing x with
  | nil => rw [show x = 0 from h, map_zero]
  | cons g l ih =>
    obtain ⟨z, h⟩ := mem_cons.1 h
    simpa [c g] using ih (fun g a => c g (.tail _ a)) h

variable (ρ) in
theorem rep_comm (g h x) : ρ g (ρ h x) = ρ h (ρ g x) := LinearMap.congr_fun ((Commute.all g h).map ρ) x

theorem sub_mem_rel (h : g ∈ Subgroup.closure {g | g ∈ l}) (x) : ρ g x - x ∈ rel ρ l := by
  induction h using Subgroup.closure_induction generalizing x with
  | mem g h =>
    change g ∈ l at h
    induction h with
    | head => exact mem_cons.2 ⟨x, by simp⟩
    | tail _ _ ih => exact Submodule.mem_sup_left ih
  | one => simp
  | mul a b _ _ ha hb => simpa using add_mem (ha (ρ b x)) (hb x)
  | inv a _ ha => simpa using neg_mem (ha (ρ a⁻¹ x))

theorem prism_move (g h : G) (s : List G) : prism id (g * ·) Φ (s.map (h * ·)) = prism id (g * ·) (fun s => Φ (s.map (h * ·))) s := by
  induction s generalizing Φ with
  | nil => rfl
  | cons x s ih => simp only [List.map_cons, prism, ih, id, List.map_map, Function.comp_def, mul_left_comm g h]

variable [DifferentialGrading M]

variable (ρ l e Φ) in
structure IsCoc : Prop where
  nil : Φ [] = 0
  deg : ∀ s, Φ s ∈ DifferentialGrading.X (s.length - 1 + e)
  eqv : ∀ g s, Φ (List.map (g * ·) s) = ρ g (Φ s)
  closed : ∀ s, d (Φ s) - cob Φ s ∈ rel ρ l

theorem IsCoc.step (h : IsCoc ρ l (tor Φ l) e) (g s) :
    d (tor Φ (g :: l) s) - cob (tor Φ (g :: l)) s + (-1 : ℤ) ^ s.length • (ρ g (tor Φ l s) - tor Φ l s) ∈ rel ρ l := by
  have c : cob (tor Φ (g :: l)) s = cob (fun t => (-1 : ℤ) ^ s.length • prism id (g * ·) (tor Φ l) t) s :=
    cob_congr fun t _ e => by simp [tor, ← e, pow_succ]
  convert zsmul_mem (prism_mem (f := id) (g := (g * ·)) (s := s) fun t _ _ => h.closed t) (-(-1) ^ s.length) using 1
  rw [c, cob_smul, cob_prism, h.eqv, List.map_id, prism_sub]
  simp only [tor, map_neg, map_zsmul, map_prism]
  module

protected theorem IsCoc.tor (h : IsCoc ρ [] Φ e) (l) : IsCoc ρ l (tor Φ l) (e + l.length) := by
  induction l with
  | nil => simpa [tor] using h
  | cons g l ih =>
    refine ⟨by simp [tor, prism], fun s => neg_mem (zsmul_mem (prism_mem fun t _ e => ?_) _), fun a s => ?_,
      fun s => mem_cons.2 ⟨-((-1 : ℤ) ^ s.length • tor Φ l s), ?_⟩⟩
    · convert ih.deg t using 2; simp only [List.length_cons]; omega
    · simp only [tor, prism_move, ih.eqv, map_neg, map_zsmul, map_prism, List.length_map]
    · convert ih.step g s using 1; simp only [map_neg, map_zsmul]; module

theorem IsCoc.d_tor (h : IsCoc ρ [] Φ e) (g l) : d (tor Φ (g :: l) [1]) - (ρ g (tor Φ l [1]) - tor Φ l [1]) ∈ rel ρ l := by
  convert (h.tor l).step g [1] using 1
  simp [cob_cons, (h.tor (g :: l)).nil]; abel

section
variable (dg : IsDifferentialGraded R M) (hρ : ∀ g, IsHom 0 (ρ g))
include hρ

theorem d_rel (h : x ∈ rel ρ l) : d x ∈ rel ρ l := map_rel d (fun g _ => (hρ g).comm) h

include dg

theorem part_rep (m g x) : dg.part m (ρ g x) = ρ g (dg.part m x) := by rw [(hρ g).deg.map_part dg dg, add_zero]

theorem conn (r : Reg ρ (g :: l)) {z} (h : d x - (ρ g z - z) ∈ rel ρ l) : d z ∈ rel ρ l :=
  r.2 _ (by simpa [dg.dd, (hρ g).comm] using neg_mem (d_rel hρ h))

theorem bounds (ex : ∀ x ∈ DifferentialGrading.X m, d x ∈ rel ρ l → ∃ w, x - d w ∈ rel ρ l) (hx : x ∈ DifferentialGrading.X m) {z w} (h : d x - (ρ g z - z) ∈ rel ρ l)
    (k : z - d w ∈ rel ρ l) : ∃ w, x - d w ∈ rel ρ (g :: l) := by
  have c : d (x - (ρ g w - w)) ∈ rel ρ l := by
    convert add_mem h (sub_mem (map_rel (ρ g) (fun a _ => rep_comm ρ g a) k) k) using 1
    simp only [map_sub, (hρ g).comm]; abel
  obtain ⟨v, hv⟩ := ex _ (dg.part_mem m (x - (ρ g w - w))) (by rw [dg.d_part]; exact map_rel _ (fun g _ => part_rep dg hρ _ g) c)
  refine ⟨v, mem_cons.2 ⟨dg.part m w, ?_⟩⟩
  rwa [map_sub, map_sub, dg.part_self hx, part_rep dg hρ, sub_right_comm] at hv

theorem exact_rel (ex : ∀ m > e, ExactAt M m) (r : Reg ρ l) (lt : e + l.length < m) : ∀ x ∈ DifferentialGrading.X m, d x ∈ rel ρ l → ∃ w, x - d w ∈ rel ρ l := by
  induction l generalizing m with
  | nil => exact fun x hx c => (ex m (by omega) x hx c).imp fun _ e => sub_eq_zero.2 e.symm
  | cons g l ih =>
    rw [List.length_cons] at lt
    intro x hx c
    obtain ⟨z, h⟩ := mem_cons.1 c
    replace h := map_rel (dg.part (m - 1)) (fun g _ => part_rep dg hρ _ g) h
    rw [map_sub, map_sub, dg.part_self (dg.d_mem hx), part_rep dg hρ] at h
    obtain ⟨w, k⟩ := ih (m := m - 1) r.1 (by omega) _ (dg.part_mem _ z) (conn dg hρ r h)
    exact bounds dg hρ (ih r.1 (by omega)) hx h k

theorem tor_fixed (h : IsCoc ρ [] Φ e) (ex : ∀ m > e, ExactAt M m) {T : M →ₗ[R] M} (hT : IsHom 0 T) (c : ∀ g x, T (ρ g x) = ρ g (T x))
    (base : ∃ w, T (Φ [1]) - Φ [1] = d w) (r : Reg ρ l) : ∃ w, T (tor Φ l [1]) - tor Φ l [1] - d w ∈ rel ρ l := by
  induction l with
  | nil => exact base.imp fun _ => sub_eq_zero.2
  | cons g l ih =>
    obtain ⟨w, k⟩ := ih r.1
    have deg := (h.tor (g :: l)).deg [1]
    refine bounds dg hρ (exact_rel dg hρ ex r.1 (by simp)) (sub_mem (by simpa only [add_zero] using hT.deg deg) deg) ?_ k
    convert sub_mem (map_rel T (fun g _ => c g) (h.d_tor g l)) (h.d_tor g l) using 1
    simp only [map_sub, hT.comm, c]; abel

theorem tor_dvd (h : IsCoc ρ [] Φ e) (r : Reg ρ l) {a c : R} {w} (cy : d x ∈ rel ρ l) (k : c • tor Φ l [1] - (a • x + d w) ∈ rel ρ l) :
    ∃ x ∈ DifferentialGrading.X e, ∃ w, d x = 0 ∧ c • Φ [1] = a • x + d w := by
  induction l generalizing x w with
  | nil =>
    refine ⟨_, dg.part_mem e x, dg.part (e + 1) w, by rw [dg.d_part, show d x = 0 from cy, map_zero], ?_⟩
    simpa [dg.d_part, tor, dg.part_self (show Φ [1] ∈ DifferentialGrading.X e by simpa using h.deg [1])] using congrArg (dg.part e) (sub_eq_zero.1 k)
  | cons g l ih =>
    obtain ⟨z, hz⟩ := mem_cons.1 cy
    obtain ⟨v, hv⟩ := mem_cons.1 k
    refine ih (w := v) r.1 (conn dg hρ r hz) (r.2 _ ?_)
    convert add_mem (sub_mem (d_rel hρ hv) (Submodule.smul_mem _ c (h.d_tor g l))) (Submodule.smul_mem _ a hz) using 1
    simp only [map_sub, map_add, map_smul, dg.d_smul, dg.dd, (hρ g).comm]; module
end

theorem exists_fix {q : ℕ} [DifferentialGrading M'] [Module (Cyc R q) M'] (dg : IsDifferentialGraded (Cyc R q) M') (pm : ∀ k, per R q k * per R q (k + 1) = 0)
    (ι : Multiplicative (ZMod q) →* G) {Φ : List G → M'} (nil : Φ [] = 0) (deg : ∀ s, Φ s ∈ DifferentialGrading.X (s.length - 1 + e))
    (eqv : ∀ g s, Φ (List.map (ι g * ·) s) = MonoidAlgebra.of R _ g • Φ s) (cl : ∀ s, d (Φ s) = cob Φ s) :
    ∃ β : Fix R q M', β ∈ DifferentialGrading.X e ∧ d β = 0 ∧ β 0 = Φ [1] := by
  let _ := Module.compHom M' (algebraMap R (Cyc R q))
  have : IsScalarTower R (Cyc R q) M' := .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨L, _, _, ⟨b⟩⟩ : ∃ (L : Type) (_ : AddCommGroup L) (_ : Module R L), Nonempty (Module.Basis (List G) R L) :=
    ⟨_, inferInstance, inferInstance, ⟨Finsupp.basisSingleOne⟩⟩
  let D := b.constr R (cob b)
  let C := b.constr R fun s => b (1 :: s)
  let ev := b.constr R Φ
  obtain ⟨A, hA⟩ : ∃ A : Cyc R q →ₐ[R] Module.End R L, ∀ g s, A (.of R _ g) (b s) = b (s.map (ι g * ·)) :=
    ⟨MonoidAlgebra.lift R _ _ ⟨⟨fun g => b.constr R fun s => b (s.map (ι g * ·)), b.ext (by simp)⟩,
      fun _ _ => b.ext (by simp [Function.comp_def, mul_assoc])⟩, by simp⟩
  have DC : D ∘ₗ C = .id - C ∘ₗ D := b.ext (by simp [D, C, map_cob, cob_cons])
  have evD (x) : d (ev x) = ev (D x) := LinearMap.congr_fun (f := (⟨d.toAddHom, fun _ => dg.d_smul _⟩ : M' →ₗ[R] M') ∘ₗ ev) (g := ev ∘ₗ D)
    (b.ext (by simp [ev, D, map_cob, cl])) x
  let V (k : ℕ) := Submodule.span R (b '' {s | s.length = k + 1})
  have key (a : Cyc R q) (x) : D (A a x) = A a (D x) ∧ ev (A a x) = a • ev x ∧ ∀ k, x ∈ V k → A a x ∈ V k := by
    induction a using MonoidAlgebra.induction_on
    next g =>
      replace hA := hA g
      generalize A (.of R _ g) = T at hA ⊢
      have h1 : D ∘ₗ T = T ∘ₗ D := b.ext fun s => by simp only [LinearMap.comp_apply, hA, D, b.constr_basis, map_cob, cob_map]
      have h2 : ev ∘ₗ T = MonoidAlgebra.of R _ g • ev := b.ext fun s => by simp only [LinearMap.comp_apply, LinearMap.smul_apply, hA, ev, b.constr_basis, eqv]
      exact ⟨by simpa only [LinearMap.comp_apply] using LinearMap.congr_fun h1 x,
        by simpa only [LinearMap.comp_apply, LinearMap.smul_apply] using LinearMap.congr_fun h2 x,
        fun k h => (Submodule.span_le (p := (V k).comap T)).2 (Set.image_subset_iff.2 fun s a =>
          Submodule.subset_span ⟨_, (List.length_map _).trans a, (hA s).symm⟩) h⟩
    next a a' h k => rw [map_add]; exact ⟨by simp [h.1, k.1], by simp [h.2.1, k.2.1, add_smul], fun n m => add_mem (h.2.2 n m) (k.2.2 n m)⟩
    next r a h => rw [map_smul]; exact ⟨by simp [h.1], by simp [h.2.1], fun n m => Submodule.smul_mem _ _ (h.2.2 n m)⟩
  obtain ⟨c, c0, cs⟩ : ∃ c : ℕ → L, c 0 = b [1] ∧ ∀ k, c (k + 1) = (-1 : ℤ) ^ k • C (A (per R q k) (c k)) :=
    ⟨fun k => k.rec (b [1]) fun k x => (-1 : ℤ) ^ k • C (A (per R q k) x), rfl, fun _ => rfl⟩
  have st (k) (h : A (per R q k) (D (c k)) = 0) : D (c (k + 1)) = (-1 : ℤ) ^ k • A (per R q k) (c k) := by
    rw [cs, map_zsmul, ← D.comp_apply C, DC]; simp [(key _ _).1, h]
  have all (k) : A (per R q k) (D (c k)) = 0 ∧ c k ∈ V k := by
    induction k with
    | zero => exact ⟨by simp [c0, D, cob_cons, per, hA, -MonoidAlgebra.of_apply], Submodule.subset_span ⟨[1], rfl, c0.symm⟩⟩
    | succ k ih =>
      refine ⟨by rw [st k ih.1, map_zsmul, ← Module.End.mul_apply, ← map_mul, mul_comm, pm]; simp, ?_⟩
      rw [cs]
      exact zsmul_mem (K := V (k + 1)) ((Submodule.span_le (p := (V (k + 1)).comap C)).2 (Set.image_subset_iff.2 fun s a =>
        Submodule.subset_span ⟨1 :: s, congrArg (· + 1) a, by simp [C]⟩) ((key _ _).2.2 k ih.2)) _
  refine ⟨fun k => ev (c k), fun k _ => ?_, funext fun k => ?_, by simp [c0, ev]⟩
  · refine Submodule.span_induction (p := fun x _ => ev x ∈ DifferentialGrading.X (e + k)) ?_ (by simp) (fun _ _ _ _ a b => by rw [map_add]; exact add_mem a b)
      (fun r _ _ a => by rw [map_smul]; exact dg.smul_mem (algebraMap R _ r) a) (all k).2
    rintro _ ⟨s, h : _ = _, rfl⟩
    simpa [ev, h, add_comm e] using deg s
  · show (-1 : ℤ) ^ k • d (ev (c k)) + (if k = 0 then 0 else per R q (k - 1)) • ev (c (k - 1)) = 0
    obtain _ | k := k
    · simp [c0, ev, cl, cob_cons, nil]
    · rw [evD, st k (all k).1]; simp [(key _ _).2.1, pow_succ, smul_smul, ← mul_pow]

end ArtinAllFields.Zeta.ZetaThetaLift.RankOneTorus
