import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.TopPolarParts
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.ArrangementExcision
noncomputable section
namespace ArtinAllFields.SphereSpectrum.PerfectRings
open Topology Function Filter
open scoped Classical nonZeroDivisors
set_option linter.unusedSectionVars false
open Meas
open ArtinSoluble.Z.K (cob ExactAt)
variable {p : ℕ} [hp : Fact p.Prime] {E 𝔞 𝔟 k J : Type} [Field E] [CharZero E] [Field k] [CharP k p] [TopologicalSpace k] [DiscreteTopology k]
  [AddCommGroup 𝔞] [Module E 𝔞] [TopologicalSpace 𝔞] [Tate 𝔞] [ContinuousConstSMul E 𝔞]
  [AddCommGroup 𝔟] [Module E 𝔟] [TopologicalSpace 𝔟] [Tate 𝔟] [ContinuousConstSMul E 𝔟] [Fintype J] [DecidableEq J]
  [One 𝔞] [One 𝔟] (D : Kernel p E 𝔞 𝔟 k) {S : Set (J → E)} {f : PseudoMeasureFunctions 𝔞 𝔟 k J} {g : PseudoMeasure (J → 𝔟) k} {ι : Type} {u : ι → J → E} {n : ℕ}

section
variable {A : Type} [CommRing A] [Algebra k A] [CharP A p] [PerfectRing k p] {B C : Subalgebra k A}

variable (p B) in
def pows : Subalgebra k A := ⟨B.toSubsemiring.map (frobenius A p), fun c => ⟨_, B.algebraMap_mem ((frobeniusEquiv k p).symm c), by rw [← RingHom.map_frobenius]; simp⟩⟩

theorem le_pows (b : Bijective fun a : A => a ^ p) (h : ∀ a, a ^ p ∈ C → a ∈ B) : C ≤ pows p B := fun a m => (b.2 a).imp fun x e => ⟨h x (by rwa [← e] at m), e⟩
theorem of_pow (b : Bijective fun a : A => a ^ p) (h : B ≤ pows p B) {a} (m : a ^ p ∈ B) : a ∈ B := let ⟨_, n, e⟩ := h m; b.1 e ▸ n

include E in
variable (E) in
theorem pi_perfect : Bijective fun a : ι → PseudoMeasure 𝔟 k => a ^ p := (PseudoMeasure.perfect 𝔟 k p E).1.comp_left
end

theorem gl_ne (γ : GL J E) {v} (n : v ≠ 0) : γ.val.mulVec v ≠ 0 := fun z => n (Matrix.mulVec_injective_of_isUnit γ.isUnit (by simp [z]))

theorem gl_onLine (γ : GL J E) {v} (n : v ≠ 0) (h : PseudoMeasure 𝔟 k) : glPs γ (onLine n h) = onLine (gl_ne γ n) h := by
  refine DFunLike.congr_fun (PseudoMeasure.hom_ext (f := (glPs γ).comp (onLine n)) fun m => ?_) h
  simp only [AlgHom.comp_apply, PseudoMeasure.map_ps, onLine_ps, glPs]; congr 1; ext; meas [mat_line]

theorem lam_perfect [PerfectRing k p] (h : g ^ p ∈ Lam 𝔟 k S) : g ∈ Lam 𝔟 k S :=
  have b := (PseudoMeasure.perfect (J → 𝔟) k p E).1
  of_pow b (lam_le (le_pows b fun _ r => reg_lam (reg_perfect p E r)) fun _ s n h m => by
    obtain ⟨g, rfl⟩ := (PseudoMeasure.perfect 𝔟 k p E).1.2 h
    exact ⟨_, onLine_lam s n (pole_perfect p E m), (map_pow ..).symm⟩) h

theorem lam_gl (γ : GL J E) (h : g ∈ Lam 𝔟 k S) : glPs γ g ∈ Lam 𝔟 k (γ.val.mulVec '' S) :=
  lam_le (B := (Lam 𝔟 k _).comap (glPs γ)) (fun _ r => (Subalgebra.mem_comap ..).2 (reg_lam (glPs_reg γ r)))
    (fun v s n _ m => by rw [Subalgebra.mem_comap, gl_onLine]; exact onLine_lam (Set.mem_image_of_mem _ s) _ m) h

theorem lam_twist (χ c) (h : g ∈ Lam 𝔟 k S) : PseudoMeasure.twist χ c g ∈ Lam 𝔟 k S :=
  lam_le (B := (Lam 𝔟 k S).comap (PseudoMeasure.twist χ c)) (fun _ r => (Subalgebra.mem_comap ..).2 (reg_lam ((tame_twist χ c).mem r)))
    (fun _ s n _ m => by rw [Subalgebra.mem_comap, onLine, twist_map]; exact onLine_lam s n (twist_pole _ _ m)) h

theorem lam_mono : Monotone (Lam 𝔟 k : Set (J → E) → _) := lam_monotone
theorem lam_empty : Lam 𝔟 k (∅ : Set (J → E)) = reg _ k := le_antisymm (lam_le le_rfl fun _ => False.elim) reg_lam

namespace Kernel
include D

variable (J) in
theorem valid : (D.arr J).Valid := D.expansion_arrangement_valid

theorem R_le_pows [PerfectRing k p] : (D.arr J).R S ≤ pows p ((D.arr J).R S) := D.R_le fun _ s n g m => by
  obtain ⟨g, rfl⟩ := (pi_perfect (p := p) E).2 g
  exact ⟨_, D.pull_R s n (D.curve_perfect m), (map_pow ..).symm⟩

theorem map_mem_Oh {σ : PseudoMeasureFunctions 𝔞 𝔟 k J →ₐ[k] PseudoMeasureFunctions 𝔞 𝔟 k J} {T} (a : ∀ f ∈ Reg _ _ k, σ f ∈ Reg _ _ k) (b : ∀ f ∈ (D.arr J).R S, σ f ∈ (D.arr J).R T)
    (h : f ∈ (D.arr J).ArrangementSubalgebra S) : σ f ∈ (D.arr J).ArrangementSubalgebra T :=
  sup_le (c := ((D.arr J).ArrangementSubalgebra T).comap σ) (fun f m => Algebra.mem_sup_left (a f m)) (fun f m => Algebra.mem_sup_right (b f m)) h

theorem twist_pull {v : J → E} (n : v ≠ 0) {φ} (s : IsSch φ) (χ c) : conj (PseudoMeasure.twist χ c) id (pull n (D.fn 1 φ)) = pull n (D.fn 1 fun y => φ y * χ (line 𝔟 v y.2)) :=
  funext fun _ => (twist_map (split_line n) χ c).trans (congrArg _ (D.fn_twist s _ _))

theorem R_perfect [PerfectRing k p] (h : f ^ p ∈ (D.arr J).R S) : f ∈ (D.arr J).R S := of_pow (pi_perfect E) D.R_le_pows h
theorem mem_Oh_of_pow_mem [PerfectRing k p] (h : f ^ p ∈ (D.arr J).ArrangementSubalgebra S) : f ∈ (D.arr J).ArrangementSubalgebra S :=
  of_pow (pi_perfect E) (sup_le (le_pows (pi_perfect E) fun _ r => Algebra.mem_sup_left (Reg.perfect p E r))
    fun _ m => (D.R_le_pows m).imp fun _ => .imp_left Algebra.mem_sup_right) h

theorem apply_mem_Lam_of_mem_Oh (h : f ∈ (D.arr J).ArrangementSubalgebra S) (x) : f x ∈ Lam 𝔟 k S :=
  sup_le (a := (D.arr J).O) (b := (D.arr J).R S) (c := (Lam 𝔟 k S).comap (Pi.evalAlgHom k (fun _ => PseudoMeasure (J → 𝔟) k) x)) (fun _ r => reg_lam (Reg.apply r x)) (D.R_le fun _ s n _ m => onLine_lam s n (D.curve_apply m (form 𝔞 _ x))) h

theorem smul_mem_arrangementFunctions {φ : (J → 𝔞) → k} (s : IsSch φ) (h : g ∈ Lam 𝔟 k S) : (φ · • g) ∈ (D.arr J).ArrangementSubalgebra S := by
  have r (g) (r : g ∈ reg (J → 𝔟) k) (φ : (J → 𝔞) → k) (s : IsSch φ) : (φ · • g) ∈ (D.arr J).ArrangementSubalgebra S := Algebra.mem_sup_left (Reg.scalar s.per r)
  let B : Subalgebra k (PseudoMeasure (J → 𝔟) k) :=
    { carrier := {g | ∀ φ : (J → 𝔞) → k, IsSch φ → (φ · • g) ∈ (D.arr J).ArrangementSubalgebra S}
      mul_mem' := fun a b φ s => by
        obtain ⟨K, c, -, z⟩ := s.grp isCompact_empty
        convert mul_mem (a φ s) (b _ (isSch_cs c 0)) using 1; ext x; by_cases m : x ∈ K <;> simp [cs, m, z]
      add_mem' := fun a b φ s => by simp only [smul_add]; exact add_mem (a φ s) (b φ s)
      algebraMap_mem' := fun c => r _ (Subalgebra.algebraMap_mem _ c) }
  refine lam_le (B := B) r (fun v m n h q φ s => ?_) h φ s
  obtain ⟨K, c, le⟩ := Tate.large _ (IsCompact.image s.2 (form 𝔞 v).continuous)
  convert mul_mem (r 1 (one_mem _) φ s) (sup_le_sup_left (le_iSup₂ (f := fun v (_ : v ∈ S) => (D.arr J).K v) v m) _ (D.exists_local c n q)) using 1
  ext x; by_cases z : φ x = 0
  exacts [by simp [z], by simp [cs_zero (y := form 𝔞 v x) (le ⟨x, subset_tsupport _ z, rfl⟩)]]

theorem R_gl (γ : GL J E) (h : f ∈ (D.arr J).R S) : glAmbientAction γ f ∈ (D.arr J).R (γ.val.mulVec '' S) :=
  D.R_le (B := ((D.arr J).R _).comap (glAmbientAction γ)) (fun v s n g m => by
    rw [Subalgebra.mem_comap, show glAmbientAction γ (pull n g) = pull (gl_ne γ n) g by ext; simp [glAmbientAction, gl_onLine, form_mat, Matrix.vecMul_transpose]]
    exact D.pull_R (Set.mem_image_of_mem _ s) _ m) h

theorem glAmbientAction_mem_Oh (γ : GL J E) (h : f ∈ (D.arr J).ArrangementSubalgebra S) : glAmbientAction γ f ∈ (D.arr J).ArrangementSubalgebra (γ.val.mulVec '' S) := D.map_mem_Oh (fun _ => (tame_map _).conj_mem _) (fun _ => D.R_gl γ) h
theorem R_twist (χ c) (h : f ∈ (D.arr J).R S) : conj (PseudoMeasure.twist χ c) id f ∈ (D.arr J).R S :=
  D.R_le (B := ((D.arr J).R S).comap (conj (PseudoMeasure.twist χ c) id)) (fun v s n g m => by
    obtain ⟨φ, t, rfl⟩ := D.mem_curve.1 m
    rw [Subalgebra.mem_comap, D.twist_pull n t]; exact D.pull_R s n (D.fn_mem 1 (t.mul (c.comp' (by fun_prop))))) h

theorem conj_twist_mem_Oh (χ c) (h : f ∈ (D.arr J).ArrangementSubalgebra S) : conj (PseudoMeasure.twist χ c) id f ∈ (D.arr J).ArrangementSubalgebra S := D.map_mem_Oh (fun _ => (tame_twist χ c).conj_mem (.id _)) (fun _ => D.R_twist χ c) h
theorem R_move (t) (h : f ∈ (D.arr J).R S) : conj (.id k _) (· + t) f ∈ (D.arr J).R S :=
  D.R_le (B := ((D.arr J).R S).comap (conj (.id k _) (· + t))) (fun v s n g m => by
    obtain ⟨φ, h, rfl⟩ := D.mem_curve.1 m
    rw [Subalgebra.mem_comap]; convert D.pull_R s n (D.fn_mem 1 (h.move (form 𝔞 v t, 0))) using 1; ext; simp [fn_move]) h

theorem conj_translate_mem_Oh (t) (h : f ∈ (D.arr J).ArrangementSubalgebra S) : conj (.id k _) (· + t) f ∈ (D.arr J).ArrangementSubalgebra S := D.map_mem_Oh (fun _ => Reg.move t) (fun _ => D.R_move t) h
theorem twist_fix (χ : AddChar (J → 𝔟) k) (c) (z : ∀ v ∈ S, ∀ a : E, χ (line 𝔟 v (a • 1)) = 1) (h : f ∈ (D.arr J).R S) : conj (PseudoMeasure.twist χ c) id f = f :=
  D.R_le (B := (conj (PseudoMeasure.twist χ c) id).equalizer (.id k _)) (fun v s n g m => by
    obtain ⟨φ, t, rfl⟩ := D.mem_curve.1 m
    have one (y) : χ (line 𝔟 v y) = 1 := D.line𝔟.dense.induction_on y (isClosed_eq (c.comp' (by fun_prop)) continuous_const) (z v s)
    simp [D.twist_pull n t, one]) h

theorem move_fix (t) (z : ∀ v ∈ S, form 𝔞 v t = 0) (h : f ∈ (D.arr J).R S) : conj (.id k _) (· + t) f = f :=
  D.R_le (B := (conj (.id k _) (· + t)).equalizer (.id k _)) (fun v s n g _ => funext fun x => by simp [z v s]) h

theorem lam_unit {v} (m : v ∈ S) (ne : v ≠ 0) {N : Set (J → 𝔟)} (h : N ∈ 𝓝 0) : ∃ (n : ℕ) (a : Fin n → J → E) (g : Fin n → PseudoMeasure (J → 𝔟) k),
    (∀ i, line 𝔟 (a i) 1 ∈ N ∧ g i ∈ Lam 𝔟 k S) ∧ ∑ i, τ k (line 𝔟 (a i) 1) * g i = 1 := by
  obtain ⟨n, c, f, e⟩ := Submodule.mem_span_set'.1 (D.one_mem_span (Q := (line 𝔟 v · ∈ N)) ((line 𝔟 v).continuous.tendsto' 0 0 (map_zero (line 𝔟 v)) h))
  choose a ha g hg q using fun i => (f i).2
  refine ⟨n, (a · • v), fun i => c i • onLine ne (g i), fun i => ⟨by simpa [line_smul] using ha i, Subalgebra.smul_mem _ (onLine_lam m ne (hg i)) _⟩, ?_⟩
  simp only [← q] at e; simpa [line_smul] using congrArg (onLine ne) e

theorem exists_section : ∃ T : PseudoMeasure (J → 𝔟) k →ₗ[k] PseudoMeasureFunctions 𝔞 𝔟 k J, (∀ g, T g 0 = g) ∧ ∀ S, ∀ g ∈ Lam 𝔟 k S, T g ∈ (D.arr J).ArrangementSubalgebra S := by
  obtain ⟨L, c, -⟩ := Tate.large (∅ : Set (J → 𝔞)) isCompact_empty
  exact ⟨.pi fun x => cs k L 0 x • .id, by simp [cs], fun _ _ => D.smul_mem_arrangementFunctions (isSch_cs c 0)⟩

theorem lam_depth (ne : ∀ i, u i ≠ 0) (sp : Submodule.span E (.range u) = ⊤) {r : ℕ} (hr : r ≠ Fintype.card J) : ExactAt (cech (Lam 𝔟 k) u) (fun _ => {0}) r := fun c m z => by
  obtain ⟨T, e, h⟩ := D.exists_section (J := J)
  obtain ⟨b, m, q⟩ := (D.valid J).depth (.inl rfl) ne sp (r := r) (by simpa) (fun s => T (c s)) (fun s l => h _ _ (m s l))
    fun s l => by rw [← ArtinSoluble.Z.K.map_cob, z s l]; exact map_zero T
  exact ⟨(b · 0), fun s l => D.apply_mem_Lam_of_mem_Oh (m s l) 0, fun s l => by simpa [e, ArtinSoluble.Z.K.cob_apply] using congrFun (q s l) 0⟩

theorem lam_exact (ne : ∀ i, u i ≠ 0) (b : Module.Basis (Fin n) E (J → E)) (e : Fin n → ι) (he : ∀ i, u (e i) = b i) {c : List ι → PseudoMeasure (J → 𝔟) k}
    (mem : ∀ s, s.length = n → c s ∈ cech (Lam 𝔟 k) u s) (cl : ∀ s, s.length = n + 1 → cob c s = 0) (z : c (.ofFn e) ∈ lower (Lam 𝔟 k) b) :
    ∃ c' : List ι → PseudoMeasure (J → 𝔟) k, (∀ s, c' s ∈ cech (Lam 𝔟 k) u s) ∧ ∀ s, s.length = n → c s = cob c' s := by
  obtain ⟨T, t, h⟩ := D.exists_section (J := J)
  obtain ⟨b, m, q⟩ := (D.valid J).exact_of_lower (.inl rfl) ne b e he (c := fun s => T (c s)) (fun s l => h _ _ (mem s l))
    (fun s l => by rw [← ArtinSoluble.Z.K.map_cob, cl s l, map_zero]) (map_lower T h z)
  exact ⟨(b · 0), fun s => D.apply_mem_Lam_of_mem_Oh (m s) 0, fun s l => by simpa [t, ArtinSoluble.Z.K.cob_apply] using congrFun (q s l) 0⟩

variable {ρ : ((J → 𝔟) → k) → PseudoMeasure (J → 𝔟) k}

theorem exists_top (r : IsRes E ρ) : ∃ c : k, c ≠ 0 ∧ ∀ (φ : J → 𝔞 → k) (ψ : J → 𝔟 → k), (∀ i, IsSch (φ i) ∧ IsSch (ψ i)) → ∀ t : k,
    ∀ F ∈ (D.arr J).R (.range (std E)), F - t • (tensorProductFunction (fun i => dif 1 (φ i)) · • ρ (tensorProductFunction ψ)) ∈ lower (D.arr J).ArrangementSubalgebra (std E) →
      F - (t * c) • ∏ i, pull (std_ne E i) (D.fn 1 fun y => φ i y.1 * ψ i y.2) ∈ lower (D.arr J).R (std E) := by
  refine (D.exists_const r).imp fun c => .imp_right fun e φ ψ s t F m h => ?_
  let o := (Fintype.equivFin J).symm
  have hb : ⇑((Pi.basisFun E J).reindex o.symm) = std E ∘ o := by ext1; simp
  have lo (X : Set (J → E) → Subalgebra k (PseudoMeasureFunctions 𝔞 𝔟 k J)) : lower X (std E ∘ o) = lower X (std E) :=
    o.iSup_congr fun i => by rw [Set.image_comp, o.image_compl, Set.image_singleton]
  have key (f) := (D.valid J).mem_lower ((Pi.basisFun E J).reindex o.symm) (f := f)
  rw [hb, lo, lo, o.surjective.range_comp] at key
  have mem (i) {S} (m : std E i ∈ S) := D.pull_R m (std_ne E i) (D.fn_mem 1 ((s i).1.prod (s i).2))
  refine key _ (sub_mem m (Subalgebra.smul_mem _ (prod_mem fun i _ => mem i (Set.mem_range_self i)) _)) ?_
  have a := map_lower (Y := (D.arr J).ArrangementSubalgebra) (.pi fun x => tensorProductFunction (fun i => dif 1 (φ i)) x • .id) (fun _ _ => D.smul_mem_arrangementFunctions (isSchwartz_tensor fun i => (s i).1.dif 1)) (e ψ fun i => (s i).2)
  have b := prod_lower (X := (D.arr J).ArrangementSubalgebra) (u := std E) (a := fun i => pull (std_ne E i) (dif 1 (φ i) · • D.pol (ψ i))) (fun _ _ h => sup_le_sup_left (iSup_le_iSup_of_subset h) _)
    (fun i => Algebra.mem_sup_right (mem i (Set.mem_singleton _))) fun i => Algebra.mem_sup_left <| by
      rw [← map_sub]
      refine pull_reg _ (Bdd.mem (sub_mem (Bdd.scalar ((s i).1.dif 1).per _) (D.curve_bdd (D.fn_mem 1 ((s i).1.prod (s i).2)))) fun x => ?_)
      simpa [dif, ← sub_mul, D.pol_mul _ (s i).2] using neg_mem (D.fn_pol 1 (fun y => φ i y.1 * ψ i y.2) x)
  convert add_mem h (Submodule.smul_mem _ t (add_mem a (Submodule.smul_mem _ c b))) using 1
  ext x; simp [prodOn, Finset.prod_smul, tensorProductFunction]; module

theorem alpha_ne (r : IsRes E ρ) : ∃ (φ : (J → 𝔞) → k) (ψ : _) (c : k), IsSch φ ∧ IsSch ψ ∧ c ≠ 0 ∧ (∀ i, Periodic φ (Pi.single i 1)) ∧
    ∀ F ∈ (D.arr J).R (.range (std E)), F - (φ · • ρ ψ) ∈ lower (D.arr J).ArrangementSubalgebra (std E) →
      ∀ x : J → 𝔞, ∑ T : Finset J, (-1 : ℤ) ^ T.card • F (x + ∑ i ∈ T, Pi.single i (1 : 𝔞)) = algebraMap k _ c := by
  obtain ⟨c, c0, top⟩ := D.exists_top r
  obtain ⟨φ₀, s₀, q, n⟩ := D.trα.ne_at D.line𝔞 one_ne_zero
  obtain ⟨φ, s, rfl⟩ := s₀.exists_dif (D.line𝔞.wild k one_ne_zero)
  rw [one_smul] at q n
  obtain ⟨L, l, -⟩ := D.line𝔟.lattice
  have t := isSch_cs (k := k) l 0
  refine ⟨tensorProductFunction fun _ => dif 1 φ, tensorProductFunction fun _ => cs k L 0, c * (-D.α 1 (dif 1 φ)) ^ Fintype.card J, isSchwartz_tensor fun _ => s.dif 1, isSchwartz_tensor fun _ => t, by simp [c0, n],
    fun i x => Finset.prod_congr rfl fun j _ => by by_cases e : j = i <;> simp [e, q _], fun F m h x => ?_⟩
  let A : PseudoMeasureFunctions 𝔞 𝔟 k J →ₗ[k] PseudoMeasure (J → 𝔟) k := ∑ T : Finset J, (-1 : ℤ) ^ T.card • LinearMap.proj (x + ∑ i ∈ T, Pi.single i (1 : 𝔞))
  have hA (F) : A F = ∑ T : Finset J, (-1 : ℤ) ^ T.card • F (x + ∑ i ∈ T, Pi.single i (1 : 𝔞)) := LinearMap.sum_apply ..
  have z : lower (D.arr J).R (std E) ≤ LinearMap.ker A := iSup_le fun i F m => by
    have e (y) : F (y + Pi.single i 1) = F y := congrFun (D.move_fix (Pi.single i 1) (Set.forall_mem_image.2 fun j (n : j ≠ i) => by simp [n]) m) y
    rw [LinearMap.mem_ker, hA, ← Finset.powerset_univ, ← Finset.insert_erase (Finset.mem_univ i), Finset.sum_powerset_insert (by simp), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun T m => ?_
    have n : i ∉ T := fun h => by simpa using Finset.mem_powerset.1 m h
    rw [Finset.sum_insert n, add_comm (Pi.single i 1), ← add_assoc, e]; simp [n, pow_succ]
  have u := s.prod t
  have step (y) : D.fn 1 (fun y => φ y.1 * cs k L 0 y.2) (y + 1) = D.fn 1 (fun y => φ y.1 * cs k L 0 y.2) y + algebraMap k _ (D.α 1 (dif 1 φ)) := by
    have := congrFun (D.fn_lin (b := 1) 1 u ((s.dif 1).prod t)) y
    rw [D.fn_const ((s.dif 1).prod t) (dif_eq_zero.2 (by simp [q _]))] at this
    rw [fn_move]; refine .trans (congrArg (D.fn 1 · y) ?_) (this.trans (by simp [cs_zero (zero_mem L)]))
    ext; simp [dif, sub_mul]
  rw [← hA, LinearMap.sub_mem_ker_iff.1 (z (top (fun _ => φ) (fun _ => cs k L 0) (fun _ => ⟨s, t⟩) 1 F m (by rwa [one_smul]))), map_smul, hA, one_mul, map_mul, ← Algebra.smul_def]
  generalize D.fn 1 (fun y => φ y.1 * cs k L 0 y.2) = g at step
  refine congrArg _ (.trans (Finset.sum_congr rfl fun T _ => ?_) ((Fintype.prod_add (fun i => -onLine (std_ne E i) (g (x i + 1))) fun i => onLine (std_ne E i) (g (x i))).symm.trans (by simp [step])))
  rw [Finset.prod_apply, ← Finset.prod_mul_prod_compl T, Finset.prod_neg, zsmul_eq_mul, mul_assoc]
  refine congrArg₂ _ (by simp) (congrArg₂ _ ?_ ?_) <;> exact Finset.prod_congr rfl (by simp +contextual)

theorem top_value (r : IsRes E ρ) : ∃ c : k, c ≠ 0 ∧ ∀ (φ : J → 𝔞 → k) (ψ : J → 𝔟 → k) (F : k →+ PseudoMeasureFunctions 𝔞 𝔟 k J), (∀ i, IsSch (φ i) ∧ IsSch (ψ i) ∧ φ i 0 = 0) →
    (∀ t, F t ∈ (D.arr J).R (.range (std E)) ∧ F t - t • (fun x => (∏ i, φ i (x i)) • ρ fun l => ∏ i, ψ i (l i)) ∈ lower (D.arr J).ArrangementSubalgebra (std E)) →
    (∀ i, ∃ (χ : AddChar 𝔟 k) (h : Continuous χ) (a : k), a ≠ 1 ∧ (∀ l, ψ i l ≠ 0 → χ l = a) ∧
      ∀ t, conj (PseudoMeasure.twist (χ.compAddMonoidHom (Pi.evalAddMonoidHom (fun _ => 𝔟) i)) (h.comp (continuous_apply i))) id (F t) = F (a * t)) →
    F 1 0 = ps (c • ∏ i, Meas.map (line 𝔟 (std E i)) (D.katz fun y => φ i y.1 * ψ i y.2)) := by
  refine (D.exists_top r).imp fun c => .imp_right fun top φ ψ F s h tw => ?_
  choose φ' s' d using fun i => (s i).1.exists_dif (D.line𝔞.wild k one_ne_zero)
  rw [one_smul] at d
  let G : PseudoMeasureFunctions 𝔞 𝔟 k J := ∏ i, pull (std_ne E i) (D.fn 1 fun y => φ' i y.1 * ψ i y.2)
  have key (T : Finset J) (m : ∀ t, F t - (t * c) • G ∈ T.sup fun i => ((D.arr J).R (std E '' {i}ᶜ)).toSubmodule) : F 1 = c • G := by
    induction T using Finset.induction with
    | empty => simpa [sub_eq_zero] using m 1
    | insert i T _ ih =>
      obtain ⟨χ, cχ, a, ne, e, tw⟩ := tw i
      obtain ⟨ξ, cξ, hξ, tw⟩ : ∃ (ξ : AddChar (J → 𝔟) k) (h : _), (∀ l, ξ l = χ (l i)) ∧ ∀ t, conj (PseudoMeasure.twist ξ h) id (F t) = F (a * t) :=
        ⟨χ.compAddMonoidHom (Pi.evalAddMonoidHom (fun _ => 𝔟) i), _, fun _ => rfl, tw⟩
      have hG : conj (PseudoMeasure.twist ξ cξ) id G = (∏ j, if j = i then a else 1) • G := by
        rw [map_prod, ← Finset.prod_smul]
        refine Finset.prod_congr rfl fun j _ => ?_
        have u := (s' j).prod (s j).2.1
        rw [D.twist_pull _ u, ← add_zero (_ • _), ← map_smul, ← map_zero (pull (𝔞 := 𝔞) (𝔟 := 𝔟) (k := k) (std_ne E j)), ← map_add, ← D.fn_zero (b := 1), ← D.fn_lin _ u .zero]
        refine congrArg _ (congrArg _ (funext fun y => ?_))
        obtain rfl | n := eq_or_ne j i
        · by_cases z : ψ j y.2 = 0 <;> simp [hξ, z, e, mul_comm a]
        · simp [hξ, n]
      simp only [Finset.sup_insert] at m
      refine ih fun t => ?_
      obtain ⟨t, rfl⟩ := (sub_ne_zero.2 ne).isUnit.dvd (a := t)
      obtain ⟨x, hx, y, hy, q⟩ := Submodule.mem_sup.1 (m t)
      have q' := congrArg (conj (PseudoMeasure.twist ξ cξ) id) q
      rw [map_add, D.twist_fix ξ cξ (Set.forall_mem_image.2 fun j (n : j ≠ i) => by simp [hξ, n]) hx, map_sub, map_smul, hG, tw, Fintype.prod_ite_eq'] at q'
      rw [show F ((a - 1) * t) - ((a - 1) * t * c) • G = conj (PseudoMeasure.twist ξ cξ) id y - y by rw [sub_mul, one_mul, map_sub]; linear_combination (norm := module) q - q']
      exact sub_mem (Finset.sup_le (a := Submodule.comap (conj (PseudoMeasure.twist ξ cξ) id).toLinearMap _)
        (fun j m _ h => Finset.le_sup (f := fun i => ((D.arr J).R (std E '' {i}ᶜ)).toSubmodule) m (D.R_twist ξ cξ h)) hy) hy
  rw [key .univ fun t => by rw [Finset.sup_univ_eq_iSup]; exact top φ' ψ (fun i => ⟨s' i, (s i).2.1⟩) t _ (h t).1 (by simp only [d]; exact (h t).2)]
  have z (i) : ψ i 0 = 0 := by obtain ⟨χ, _, a, ne, e, -⟩ := tw i; exact by_contra fun n => ne ((e 0 n).symm.trans χ.map_zero_eq_one)
  have d (i x) : φ' i (x + 1) - φ' i x = φ i x := congrFun (d i) x
  simp [G, fn, kr, dif, ← sub_mul, d, z, (s _).2.2, int_zero, -zero_add]

theorem katz_apply {φ : 𝔞 × 𝔟 → k} {ψ : 𝔟 → k} (h : IsSch φ) (c : Continuous ψ) : D.katz φ ψ = D.μ fun y => φ y * ψ y.2 := D.katz_eq h c

end Kernel
end ArtinAllFields.SphereSpectrum.PerfectRings
