import Gln.ArtinConjecture.AllFields.EveryField.Operators.TameConstantTerm.ClassicalVector
import Gln.ArtinConjecture.AllFields.EveryField.Operators.CubeLemmas
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Matrix Function MvPolynomial
namespace ArtinAllFields.EF.Op.Tm
open ArtinSoluble.L.Op ArtinSoluble.L.Loc
open ArtinSoluble.C.Rec (M Pole)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k J J' : Type} [Field k] [NumberField k] (Q : Quad p k 𝔈) (s : Bool) [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
open ArtinSoluble.Z.K (gauss herm cob push)
open scoped ComplexOrder

variable (k) in
def co (Z : Set J) : Submodule k (J → k) := .pi Z fun _ => ⊥

@[simp] theorem mem_co {k : Type} [Field k] {Z : Set J} {w : J → k} : w ∈ co k Z ↔ ∀ j ∈ Z, w j = 0 := .rfl

def fm (σ : k →+* ℂ) (v : GL J k × Set J) : Matrix J J ℂ :=
  (v.1⁻¹.val.map σ)ᵀ * diagonal (fun j => if j ∈ v.2 then 1 else 0) * (v.1⁻¹.val.map σ).map star

theorem herm_mul (A H : Matrix J J ℂ) (z w) : herm (Aᵀ * H * A.map star) z w = herm H (A *ᵥ z) (A *ᵥ w) := by
  rw [herm, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, herm]
  congr 2; ext i; exact ((starRingEnd ℂ).map_mulVec A w i).symm

theorem isForm_coordSubspace_map (σ : k →+* ℂ) (v : GL J k × Set J) : IsForm σ ((co k v.2).map v.1.val.mulVecLin) (fm σ v) := by
  have pos : (diagonal fun j => if j ∈ v.2 then (1 : ℂ) else 0).PosSemidef := .diagonal fun j => by dsimp only; split_ifs <;> simp
  refine ⟨pos.mul_mul_conjTranspose_same _, fun z => ?_⟩
  have mv (A : Matrix J J k) (c) : A.map σ *ᵥ σ ∘ c = σ ∘ (A *ᵥ c) := _root_.funext fun i => (σ.map_mulVec A c i).symm
  have e (w : J → ℂ) : herm (diagonal fun j => if j ∈ v.2 then 1 else 0) w w = 0 ↔ w ∈ co ℂ v.2 := by
    simpa [herm, _root_.funext_iff, mulVec_diagonal] using pos.dotProduct_mulVec_zero_iff (x := star w)
  rw [fm, herm_mul, e]
  refine ⟨fun h => ?_, fun h => (Submodule.span_le (p := (co ℂ v.2).comap (v.1⁻¹.val.map σ).mulVecLin)).2 ?_ h⟩
  · have : z = ∑ j, (v.1⁻¹.val.map σ *ᵥ z) j • σ ∘ (v.1.val *ᵥ Pi.single j 1) := by
      trans v.1.val.map σ *ᵥ v.1⁻¹.val.map σ *ᵥ z
      · rw [mulVec_mulVec, ← Matrix.map_mul]; simp
      · generalize v.1⁻¹.val.map σ *ᵥ z = w; ext; simp [mulVec, dotProduct, mul_comm]
    refine this ▸ sum_mem fun j _ => ?_
    by_cases m : j ∈ v.2
    · rw [show (v.1⁻¹.val.map σ *ᵥ z) j = 0 from h j m, zero_smul]; exact zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨Pi.single j 1, mem_co.2 fun i h => by simp [ne_of_mem_of_not_mem h m], rfl⟩, rfl⟩)
  · rintro _ ⟨_, ⟨y, m, rfl⟩, rfl⟩
    simpa [mv] using m

variable {Q s} [Nonempty J] {Ω : ℂ_[p]} {μ : (k → ℤ) → Pole p Unit → ℂ_[p]} {𝔠 : Cut p} {κ : List (FramedVertex k J) → ((J → k) → ℤ) → Pole p J → ℂ_[p]} {d d' : ℕ}
  {φ : (J → k) → ℤ}

theorem exists_beta (h : Q.IsKernel 𝔠 μ κ) (hμ : Q.IsEis s Ω μ) (g : GL J k) (φ) (x : Ker.Data p J d d') : ∃ β : List (GL J k × Set J) → ℂ_[p],
    (∀ γ : GL J k, φ ∘ γ.val.mulVec = φ → x.act Q s γ = x → ∀ t : List (GL J k × Set J), β (t.map fun v => (γ * v.1, v.2)) = β t) ∧
    (∀ t j, (∀ v ∈ t, (co k v.2).map v.1.val.mulVecLin = co k v.2 ∧ j ∉ v.2) → β t = 0) ∧
    ∀ u : J → GL J k × Set J, (∀ j, (co k (u j).2).map (u j).1.val.mulVecLin = co k (u j).2) → Good 𝔠 (Set.range fun j => co k (u j).2) φ →
      M.pair (κ (tup fun j => ⟨(u j).1 * g, co k (u j).2⟩) φ) (x.vec Q s) =
        Q.per Ω (d + Fintype.card J) d' * (Q.ι (gauss (fun j => fm (Q.emb s) (u j)) (x.fr Q s φ)) + cob β (tup u)) := by
  let _ : MulAction (GL J k) (Set J) := { smul := fun _ Z => Z, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  obtain ⟨β, co', z, e⟩ := h.exists_cob (I := GL J k × Set J) hμ (.id _) (fun γ i h => mul_eq_right.1 (congrArg Prod.fst h))
    (v := fun v => ⟨v.1 * g, (co k v.2).map v.1.val.mulVecLin⟩) (fun γ v => mul_smul γ v.1 (FramedVertex.mk g (co k v.2))) (isForm_coordSubspace_map _) (fun γ v z w => by
      simp only [fm, herm_mul, mulVec_mulVec, ← Matrix.map_mul, ← Units.val_mul, Prod.smul_fst, smul_eq_mul, _root_.mul_inv_rev, MonoidHom.id_apply,
        inv_mul_cancel_right]; rfl) d d'
  refine ⟨(β · (x.fr Q s φ)), fun γ a b t => ?_, fun t j h => LinearMap.congr_fun (z t (.inl ?_)) _, fun u st gd => ?_⟩
  · have := x.push_fr Q s γ φ
    rw [a, b] at this
    exact (congrArg _ this.symm).trans (co'.smul γ t _)
  · refine (Submodule.ne_bot_iff _).2 ⟨Pi.single j 1, Submodule.mem_sInf.2 (Set.forall_mem_image.2 fun v m => ?_), by simp⟩
    exact (h v m).1.ge <| mem_co.2 fun i k => by simp [ne_of_mem_of_not_mem k (h v m).2]
  · have := e u φ (by simpa only [st]) x.Ψ x.cc x.P x.R x.hP x.hR
    simp only [comp_def, st] at this
    exact this

variable (k J) in
def axes (g : GL J k) : List (FramedVertex k J) := tup fun i => ⟨g, LinearMap.ker (LinearMap.proj i)⟩

theorem co_single (j : J) : co k {j} = LinearMap.ker (LinearMap.proj j) := by ext; simp

theorem pair_axes (h : Q.IsKernel 𝔠 μ κ) (hμ : Q.IsEis s Ω μ) (gd : Good 𝔠 (Ker.axes k J) φ) (x : Ker.Data p J d d') :
    M.pair (κ (axes k J 1) φ) (x.vec Q s) = Q.per Ω (d + Fintype.card J) d' * Q.ι (gauss (fun i => .single i i 1) (x.fr Q s φ)) := by
  obtain ⟨β, -, z, e⟩ := exists_beta h hμ 1 φ x
  have := e (fun j => (1, {j})) (by simp) (by simpa only [co_single])
  have f (j : J) : fm (Q.emb s) (1, {j}) = .single j j 1 := by simp [fm, ← diagonal_single, Pi.single_apply]
  rw [Ker.cob_eq_zero fun t le l => ?_] at this
  · simpa only [co_single, f, mul_one, add_zero, axes] using this
  obtain ⟨j, n⟩ : ∃ j : J, (1, {j}) ∉ t := not_forall.1 fun h => by
    have := (Finset.card_le_card_of_injOn (s := .univ) _ (fun j _ => List.mem_toFinset.2 (h j)) fun _ _ _ _ => by simp).trans t.toFinset_card_le
    rw [Ker.length_tup_eq_card] at l
    simp [← l] at this
  refine z t j fun v m => ?_
  obtain ⟨i, rfl⟩ := Ker.mem_tuple_iff.1 (le m)
  exact ⟨by simp, by rintro rfl; exact n m⟩

theorem good_chain {V A I : Type} [AddCommGroup V] [Module k V] [AddCommGroup A] {φ : V → A} {U : I → Submodule k V} {t : List I} {𝒰 : Set (Submodule k V)}
    (g₀ : Good 𝔠 𝒰 φ) (ch : t.Pairwise (U · ≤ U ·)) (g : ∀ i ∈ t, U i ≠ ⊥ → Good 𝔠 {U i} φ) : Good 𝔠 (subs U t) φ := by
  induction ch with
  | nil => exact g₀.mono le_rfl (by simp [subs])
  | @cons i t le _ ih =>
    obtain ⟨a, b⟩ := List.forall_mem_cons.1 g
    rw [show subs U (i :: t) = insert (U i) (subs U t) by ext; simp [subs, eq_comm]]
    refine ⟨g₀.1, g₀.2, Set.forall_mem_insert.2 ⟨(eq_or_ne (U i) ⊥).elim (· ▸ g₀.2) fun n => (a n).miss _ rfl, (ih b).miss⟩, fun 𝒯 l => ?_⟩
    by_cases m : U i ∈ 𝒯
    · rw [(sInf_le m).antisymm (le_sInf fun _ h => (l h).elim ge_of_eq fun ⟨_, h, e⟩ => e ▸ le _ h)]
      exact fun n => by simpa [n] using (a n).kill _ le_rfl
    · exact (ih b).kill 𝒯 ((Set.subset_insert_iff_of_notMem m).1 l)

theorem cube_theta {D L : Type} [Fintype D] [Fintype L] [Nonempty L] (h : Q.IsKernel 𝔠 μ κ) (hμ : Q.IsEis s Ω μ) (g : GL J k) (x : Ker.Data p J d d')
    (card : Fintype.card (D ⊕ L) = Fintype.card J) (γ : Set D → GL J k) (Z : Set L → Set J) (st : ∀ T T', (co k (Z T')).map (γ T).val.mulVecLin = co k (Z T'))
    (gd : ∀ t : List (Set L), t.Pairwise (· ⊆ ·) → (∀ T ∈ t, ¬ ∀ i, i ∈ T) → Good 𝔠 (subs (fun T => co k (Z T)) t) φ) (deg : ∀ i, ∃ j, ∀ T, i ∈ T → j ∉ Z T)
    (inv : ∀ i, ∃ δ : GL J k, φ ∘ δ.val.mulVec = φ ∧ x.act Q s δ = x ∧ ∀ T, i ∉ T → γ (insert i T) = δ * γ T) :
    cube (susp (fun T : Set (D ⊕ L) => ∀ i, .inr i ∈ T) fun t => M.pair (κ (t.map fun T => ⟨γ (.inl ⁻¹' T) * g, co k (Z (.inr ⁻¹' T))⟩) φ) (x.vec Q s)) id =
      Q.per Ω (d + Fintype.card J) d' * Q.ι (cube (susp (fun T : Set (D ⊕ L) => ∀ i, .inr i ∈ T) <| Ker.ofTup fun u =>
        gauss (fun j => fm (Q.emb s) (γ (.inl ⁻¹' u j), Z (.inr ⁻¹' u j))) (x.fr Q s φ)) id) := by
  obtain ⟨β, sy, z, e⟩ := exists_beta h hμ g φ x
  let v (T : Set (D ⊕ L)) := (γ (.inl ⁻¹' T), Z (.inr ⁻¹' T))
  set top := fun T : Set (D ⊕ L) => ∀ i, .inr i ∈ T
  have : cube (susp top (cob fun t => β (t.map v))) id = 0 := by
    refine (cube_congr fun t _ l => (cob_susp (l.map _ fun _ _ l h i => l (h i))).symm).trans (cube_cob ?_)
    rintro (i | i) t n
    · obtain ⟨δ, a, b, c⟩ := inv i
      simp only [susp_map, top, id, Set.mem_insert_iff, reduceCtorEq, false_or]
      refine susp_congr fun _ => .trans (congrArg β ?_) (sy δ a b _)
      simp only [List.map_map]
      refine List.map_congr_left fun T m => Prod.ext (.trans (congrArg γ ?_) (c _ (n T (List.dropLast_subset _ m)))) (congrArg Z ?_) <;> ext <;> simp
    · obtain ⟨j, h⟩ := deg i
      rw [List.map_id, susp_none (top := top) (s := t) fun T m h => n T m (h i), susp_map]
      exact susp_zero fun _ => z _ j (List.forall_mem_map.2 (List.forall_mem_map.2 fun T _ => ⟨st _ _, h _ (.inl rfl)⟩))
  have add (a b : _ → ℂ_[p]) : cube (susp top a) id + cube (susp top b) id = cube (susp top fun t => a t + b t) id := by
    simpa using (cube_susp_sum (top := top) (v := id) .univ (cond · a b)).symm
  rw [← add_zero (Q.ι _), ← this, map_cube_susp, add]
  refine .trans (cube_susp (fun _ => .rfl) fun t _ l n => ?_) (map_cube_susp (AddMonoidHom.mulLeft (Q.per Ω (d + Fintype.card J) d')) ..).symm
  have gd := gd (t.map (Sum.inr ⁻¹' ·)) (l.map _ fun _ _ => Set.preimage_mono) (List.forall_mem_map.2 n)
  obtain ⟨u, rfl⟩ := (Ker.length_ne_card_or_eq_tup (J := J) t).resolve_left (by omega)
  rw [Ker.subs_map_eq_subs_comp, Ker.subs_tup_eq_range] at gd
  rw [List.map_id, ← ArtinSoluble.Z.K.cob_map, Ker.map_tup_eq_tup_comp, Ker.map_tup_eq_tup_comp, Ker.ofTup_apply_tup]
  exact e (v ∘ u) (fun _ => st _ _) gd

omit [Nonempty J]

theorem exists_coords {A B : Type} [Field A] [Field B] (ι : A →+* B) (X : Finset B) : ∃ (I : Type) (_ : Fintype I) (h : I → B →+ A) (b : I → B),
    (∀ i c x, h i (x * ι c) = h i x * c) ∧ ∀ x ∈ X, x = ∑ i, b i * ι (h i x) := by
  let _ := ι.toAlgebra
  let b := Module.Free.chooseBasis A B
  refine ⟨X.biUnion fun x => (b.repr x).support, inferInstance, fun i => (b.coord i).toAddMonoidHom, (b ·), fun i c x => ?_, fun x m => ?_⟩
  · rw [mul_comm x, mul_comm _ c]; exact (b.coord i).map_smul c x
  · refine (b.linearCombination_repr x).symm.trans ?_
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun x => (b.repr x).support) m) _ (by simp), ← Finset.sum_coe_sort]
    exact Fintype.sum_congr _ _ fun _ => mul_comm (ι _) _

theorem exists_homog {B : Type} [Field B] (ι : ℂ →+* B) (P : MvPolynomial J B) : ∃ (I : Type) (_ : Fintype I) (d : I → ℕ) (f : I → MvPolynomial J ℂ) (b : I → B),
    (∀ i, (f i).IsHomogeneous (d i)) ∧ (∀ u, P.eval (ι ∘ u) = ∑ i, b i * ι ((f i).eval u)) ∧
    ∀ i (A : Matrix J J ℂ), (∀ u, P.eval (A.map ι *ᵥ u) = P.eval u) → linSubst A (f i) = f i := by
  obtain ⟨I, _, h, b, lin, e⟩ := exists_coords ι (P.support.image P.coeff)
  let f (i) : MvPolynomial J ℂ := ∑ m ∈ P.support, monomial m (h i (P.coeff m))
  have ev (i u) : (f i).eval u = h i (P.eval (ι ∘ u)) := by
    rw [eval_eq _ P]; simp only [f, map_sum, eval_monomial, Function.comp_apply, ← map_pow, ← map_prod, lin]; rfl
  refine ⟨Σ i, Fin ((f i).totalDegree + 1), inferInstance, (·.2), fun i => homogeneousComponent i.2 (f i.1), (b ·.1),
    fun _ => homogeneousComponent_isHomogeneous .., fun u => ?_, fun ⟨i, n⟩ A inv => ?_⟩
  · have (f : MvPolynomial J ℂ) := (Finset.sum_range _).symm.trans (sum_homogeneousComponent f)
    simp only [Fintype.sum_sigma, ← Finset.mul_sum, ← map_sum, this, ev]
    simp only [eval_eq _ P, map_sum, Function.comp_apply, ← map_pow, ← map_prod, lin, Finset.mul_sum, map_mul, ← mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m k => by rw [← Finset.sum_mul, ← e _ (Finset.mem_image_of_mem _ k)]
  have c (f : MvPolynomial J ℂ) (n) : linSubst A (homogeneousComponent n f) = homogeneousComponent n (linSubst A f) := by
    induction f using MvPolynomial.induction_on' with
    | add _ _ a b => simp only [map_add, a, b]
    | monomial m r =>
      have := isHomogeneous_monomial (d := m) r rfl
      rw [homogeneousComponent_of_mem this, homogeneousComponent_of_mem (Ker.homog_linSubst A this), apply_ite (linSubst A), map_zero]
  refine (c ..).trans (congrArg _ (MvPolynomial.funext fun u => ?_))
  rw [Ker.eval_linSubst, ev, ev, ← inv (ι ∘ u), show ι ∘ (A *ᵥ u) = _ from _root_.funext (ι.map_mulVec A u)]

end ArtinAllFields.EF.Op.Tm
