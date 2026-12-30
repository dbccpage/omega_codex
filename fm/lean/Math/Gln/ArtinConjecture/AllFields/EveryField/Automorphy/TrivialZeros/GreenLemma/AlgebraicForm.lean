import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.ChebotarevFieldCase
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.Cramer
noncomputable section
namespace ArtinAllFields.EF.MC.GreenLemmaOverField
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Gal
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {ι Λ A Q k : Type} [Fintype ι] [DecidableEq ι]
  [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [CommRing A] [CommRing Q] [Field k] {ρ : MatRep F.G ι Λ} {S T : F.Lev} {g : F.G} {q : F.Prime}

namespace CramerClasses
open Matrix Det
variable [Algebra Λ A] [Algebra Λ Q] {u : B.PrimesAboveP F.K} {z : Place p}

theorem isContCocycle_tensor_map {b} (h : IsContCocycle Λ ((cpt ρ u).tensor A) ∅ b) (a : A →ₗ[Λ] Q) : IsContCocycle Λ ((cpt ρ u).tensor Q) ∅ fun g i => a (b g i) :=
  h.map (a.compLeft ι) fun g x => show a ∘ mvec (cpt ρ u g) x = mvec (cpt ρ u g) (a ∘ x) by ext; simp [mvec]

variable (u z) in
def atU (b : Place p × Place p → ι → A) (g : u.K.fixingSubgroup) : ι → A := b (z, B.loc F.K u.emb g • z)

theorem isContCocycle_atU (hz : z ∈ tames T) {U b} (h : b ∈ ρ.H1 Λ U (tames T) A) : IsContCocycle Λ ((cpt ρ u).tensor A) ∅ (atU u z b) :=
  have a := IsSymbol.cocycle h (fun g => (defect B hz).stable g g.2) hz
  ⟨fun g k => by rw [atU, map_mul]; exact a.1 _ _, a.2.comp (B.loc F.K u.emb).continuous, nofun⟩

theorem isContCocycle_coboundary (h : ρ.IsRep Λ T.set) (l : ι) : IsContCocycle Λ ((cpt ρ u).tensor Λ) ∅ fun g => cpt ρ u g *ᵥ Pi.single l 1 - Pi.single l 1 :=
  ⟨fun g k => show _ = _ + cpt ρ u g *ᵥ _ by rw [map_mul, mulVec_sub, mulVec_mulVec]; abel,
    .sub (.pi fun i => by simp only [mulVec_single_one]; exact (h.cont i l).comp (B.loc F.K u.emb).continuous) (.const _), nofun⟩

theorem exists_coord (h : ρ.IsRep Λ T.set) (hz : z ∈ tames T) {c c' : Conds B F ι Q} (off : ∀ v ≠ u, c' v = c v)
    (cyc : IsCycles (algebraMap Λ Q) ρ c) (cyc' : IsCycles (algebraMap Λ Q) ρ c') (un : IsUnit (xi (algebraMap Λ Q) ρ T c)) (un' : IsUnit (xi (algebraMap Λ Q) ρ T c'))
    {m : Half u × ι → _} (hm : ∀ j, m j ∈ syms Q ρ T.set (tames T)) {s : Q} (us : IsUnit s) (e : ∀ j i, vals z c (m j) i = if i = ⟨u, j⟩ then s else 0) :
    ∃ t : (u.K.fixingSubgroup → ι → Q) →ₗ[Q] Half u × ι → Q, (∀ j, t (atU u z (m j)) = Pi.single j 1) ∧ (∀ b, (∀ i, (c' u i).val b = 0) → t b = 0) ∧
      ∀ b i, (c' u i).val b = ∑ j, t b j * (c' u i).val (atU u z (m j)) := by
  let Φ := Fintype.linearCombination Q fun j i => (c' u i).val (atU u z (m j))
  obtain ⟨v, hv⟩ := us.exists_left_inv
  have surj : Function.Surjective Φ := fun y => by
    obtain ⟨b, hb, k⟩ := exists_vals h hz cyc' (un'.unit⁻¹.1 • fun i : Idx B F ι => Pi.single (M := fun v : B.PrimesAboveP F.K => Half v × ι → Q) u y i.1 i.2)
    rw [smul_smul, un'.mul_val_inv, one_smul] at k
    have := eq_zero (b := ∑ j, (vals z c b ⟨u, j⟩ * v) • m j - b) h hz cyc un (sub_mem (sum_mem fun j _ => Submodule.smul_mem _ _ (hm j)) hb) <| by
      ext ⟨w, i⟩
      obtain rfl | ne := eq_or_ne w u
      · simp [e, mul_assoc, hv]
      · simp [e, ne, show vals z c b ⟨w, i⟩ = vals z c' b ⟨w, i⟩ by simp [vals, off w ne], k]
    rw [← sub_eq_zero.1 this] at k
    refine ⟨fun j => vals z c b ⟨u, j⟩ * v, funext fun i => ?_⟩
    have := congrFun k ⟨u, i⟩
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.single_eq_same] at this
    exact (Finset.sum_apply ..).trans this
  let Ψ := LinearEquiv.ofBijective Φ (OrzechProperty.bijective_of_surjective_endomorphism Φ surj)
  exact ⟨Ψ.symm.toLinearMap ∘ₗ .pi fun i => formValueLinear (c' u i), fun j => Ψ.symm_apply_eq.2 (show (fun i => (c' u i).val (atU u z (m j))) = Φ (Pi.single j 1) by simp [Φ]),
    fun b h => Ψ.symm.map_eq_zero_iff.2 (funext h), fun b i => (congrFun (Ψ.apply_symm_apply fun i => (c' u i).val b) i).symm.trans (Finset.sum_apply ..)⟩

theorem cycle_of {f : Λ →+* Q} {d : Form u.K.fixingSubgroup ι Q} (h : ∀ l, d.val (fun g i => f ((cpt ρ u g *ᵥ Pi.single l 1 - Pi.single l 1 : ι → Λ) i)) = 0) (v) :
    d.val (fun g => (cpt ρ u g).map f *ᵥ v - v) = 0 := by
  have : formValueLinear d ∘ₗ (.pi fun g => ((cpt ρ u g).map f).mulVecLin - LinearMap.id) = 0 :=
    (Pi.basisFun Q ι).ext fun l => .trans (congrArg d.val (by ext; simp [Pi.single_apply])) (h l)
  exact LinearMap.congr_fun this v

theorem of_cycle {f : Λ →+* Q} {c : Conds B F ι Q} (h : IsCycles f ρ c) (j l) :
    (c u j).val (fun g i => f ((cpt ρ u g *ᵥ Pi.single l 1 - Pi.single l 1 : ι → Λ) i)) = 0 :=
  .trans (congrArg _ (by ext; simp [Pi.single_apply])) (h u j (Pi.single l 1))

theorem vanish [CharZero k] {π : A →+* k} {c : Conds B F ι A} (h : Centre ρ S T g (π.comp (algebraMap Λ A)) (c.map π))
    (root : ((ρ g).map (π.comp (algebraMap Λ A))).charpoly.IsRoot 1) (hz : z ∈ tames T) {m : Half u × ι → _} (hm : ∀ j, m j ∈ ρ.H1 Λ T.set (tames T) A)
    {s : A} (s0 : π s ≠ 0) (e : ∀ j i, vals z c (m j) i = if i = ⟨u, j⟩ then s else 0) [Algebra A Q] (𝓖 : Submodule A Q)
    (t : Half u × ι → (u.K.fixingSubgroup → ι → A) →ₗ[A] Q) (tm : ∀ j i, t j (atU u z (m i)) ∈ 𝓖)
    (bd : ∀ j l, t j (fun g i => algebraMap Λ A ((cpt ρ u g *ᵥ Pi.single l 1 - Pi.single l 1 : ι → Λ) i)) ∈ 𝓖)
    (good : ∀ q, Adm S T g q → ∃ b ∈ ρ.H1 Λ (T.set ∪ q.place.prime F.G) (tames T) A, vals z c b = 0 ∧
      (ρ (frob q)).map (algebraMap Λ A) *ᵥ b (z, tau q • z) = b (z, tau q • z) ∧ ∃ ℓ, ℓ ᵥ* (ρ (frob q)).map (algebraMap Λ A) = ℓ ∧ π (ℓ ⬝ᵥ b (z, tau q • z)) ≠ 0 ∧
      ∑ j, (ℓ ⬝ᵥ m j (z, frob q • z)) • t j (atU u z b) ∈ 𝓖) : ∃ s, π s ≠ 0 ∧ ∀ b, IsContCocycle Λ ((cpt ρ u).tensor A) ∅ b → ∀ j, s • t j b ∈ 𝓖 := by
  let _ := (π.comp (algebraMap Λ A)).toAlgebra
  let π' : A →ₗ[Λ] k := AlgHom.toLinearMap ⟨π, fun _ => rfl⟩
  obtain ⟨W, mem⟩ : ∃ W : Submodule A (Half u × ι → u.K.fixingSubgroup → ι → A), ∀ b, b ∈ W ↔ ∑ j, t j (b j) ∈ 𝓖 := ⟨𝓖.comap (∑ j, t j ∘ₗ .proj j), by simp⟩
  have sm {b} (hb : IsContCocycle Λ ((cpt ρ u).tensor A) ∅ b) (a : A) : IsContCocycle Λ ((cpt ρ u).tensor A) ∅ (a • b) := isContCocycle_tensor_map hb (.mulLeft Λ a)
  refine (full h.isRep (h.reg u) W (fun d o j b hb => ?_) fun y => isContCocycle_tensor_map (A := Λ) y.2 (Algebra.linearMap Λ A)).imp fun s => .imp_right fun k b hb j => by
    have := (mem _).1 (k _ fun i => sm hb (if i = j then 1 else 0))
    simp only [Pi.smul_apply, map_smul] at this; simpa using this
  replace o {b} (hb : IsContCocycle Λ ((cpt ρ u).tensor A) ∅ b) (a : _ → A) (m : ∑ j, a j • t j b ∈ 𝓖) : ∑ j, (d j).val (fun g i => π (b g i)) * π (a j) = 0 := by
    simpa [Form.val, Finsupp.mul_sum, mul_comm, mul_left_comm] using o (fun j => a j • b) ((mem _).2 (by simpa)) fun j => sm hb _
  have one (j) {b} (hb : IsContCocycle Λ ((cpt ρ u).tensor A) ∅ b) (m : t j b ∈ 𝓖) : (d j).val (fun g i => π (b g i)) = 0 := by
    simpa using o hb (fun i => if i = j then 1 else 0) (by simpa)
  have gl (b : Place p × Place p → ι → A) (i) : ((c.map π).glue i).val (fun g l => π (b (z, g • z) l)) = π (vals z c b i) :=
    (glue_eq (b := fun t i => π (b t i)) i).trans (vals_map π i)
  obtain ⟨a, ha⟩ := Centre.vanish (k := k) h root hz (m := fun j t i => π (m j t i)) (fun j => map_mem (hm j) π')
    (Fintype.linearIndependent_iff.2 fun a h j => by simpa [gl, e, apply_ite π, s0] using congrFun h ⟨u, j⟩) (d := d)
    (fun j => cycle_of fun l => one j (isContCocycle_tensor_map (isContCocycle_coboundary h.isRep l) (Algebra.linearMap Λ A)) (bd j l)) (fun q adm => by
      obtain ⟨b, hb, v, fix, ℓ, hℓ, ne, m⟩ := good q adm
      have := o (isContCocycle_atU hz hb) _ m
      simp only [π.map_dotProduct] at this ne
      exact ⟨fun t i => π (b t i), map_mem hb π', by simp [gl, v], funext fun i => (π.map_mulVec ..).symm.trans (congrArg π (congrFun fix i)), π ∘ ℓ,
        funext fun i => (π.map_vecMul ..).symm.trans (congrArg π (congrFun hℓ i)), ne, this⟩) j
  have k {b} (hb : IsContCocycle Λ ((cpt ρ u).tensor A) ∅ b) : (d j).val (fun g i => π (b g i)) = ∑ i, a i * π ((c u i).val b) := by
    simp only [map_val]; exact mval_eq_sum_of_on_eq_sum (A := k) (M := k) h.isRep (h.reg u) (isContCocycle_tensor_map hb π') ha
  have (l : Half u × ι) : a l = 0 := by
    have : ∑ i, a i * π (vals z c (m l) ⟨u, i⟩) = 0 := (k (isContCocycle_atU hz (hm l))).symm.trans (one j (isContCocycle_atU hz (hm l)) (tm j l))
    simpa [e, apply_ite π, s0] using this
  simp [k hb, this]

end CramerClasses

open CramerClasses Det Matrix in
theorem Centre.span [CharZero k] [Algebra A Q] {f : Λ →+* A} {π : A →+* k} {c : Conds B F ι A} (h : Centre ρ S T g (π.comp f) (c.map π))
    (root : ((ρ g).map (π.comp f)).charpoly.IsRoot 1) (cyc : IsCycles f ρ c) (un : ∀ s, π s ≠ 0 → IsUnit (algebraMap A Q s)) (u : B.PrimesAboveP F.K)
    {c' : Conds B F ι Q} (off : ∀ v ≠ u, c' v = c.map (algebraMap A Q) v) (cyc' : IsCycles ((algebraMap A Q).comp f) ρ c')
    (unit : IsUnit (MC.xi ((algebraMap A Q).comp f) ρ T c')) (𝓖 : Submodule A Q) (one : 1 ∈ 𝓖)
    (good : ∀ q, Adm S T g q → ∃ e ℓ w, (ρ (frob q)).map f *ᵥ e = e ∧ ℓ ᵥ* (ρ (frob q)).map f = ℓ ∧ π (ℓ ⬝ᵥ e) ≠ 0 ∧
      IsGreen ρ T q ((algebraMap A Q).comp f) c' (algebraMap A Q ∘ e) w ∧ (algebraMap A Q ∘ ℓ) ⬝ᵥ w ∈ 𝓖) :
    ∃ m : Half u × ι → contCocycles Λ (cpt ρ u).lin ∅ →₀ A, ∀ z, ∃ s, π s ≠ 0 ∧ ∃ t : _ → Q, (∀ j, t j ∈ 𝓖) ∧ ∀ i,
      s • (c' u i).on ((algebraMap A Q).comp f) (cpt ρ u) z =
        ∑ j, t j * Finsupp.linearCombination A ((c' u i).on ((algebraMap A Q).comp f) (cpt ρ u)) (m j) := by
  let _ := f.toAlgebra
  let _ := ((algebraMap A Q).comp f).toAlgebra
  let a : A →ₗ[Λ] Q := AlgHom.toLinearMap ⟨algebraMap A Q, fun _ => rfl⟩
  obtain ⟨z, hz⟩ := h.ne
  have s0 : π (MC.xi f ρ T c) ≠ 0 := by rw [map_xi]; exact h.xi
  choose m hm e using fun j => exists_vals h.isRep hz cyc (Pi.single ⟨u, j⟩ 1)
  replace e (j i) : vals z c (m j) i = if i = ⟨u, j⟩ then MC.xi f ρ T c else 0 := by simp [e, Pi.single_apply, RingHom.algebraMap_toAlgebra]
  let up (b : Place p × Place p → ι → A) (t i) := algebraMap A Q (b t i)
  have hup {U b} (h : b ∈ ρ.H1 Λ U (tames T) A) : up b ∈ syms Q ρ U (tames T) := map_mem h a
  obtain ⟨t, tm, t0, eq⟩ := exists_coord h.isRep hz off
    (fun v i => cycle_of fun l => (map_val (c v i) (algebraMap A Q) _).symm.trans ((congrArg _ (of_cycle cyc i l)).trans (map_zero _))) cyc'
    (by have := un _ s0; rwa [map_xi] at this) unit (fun j => hup (hm j)) (un _ s0) fun j i => by rw [vals_map, e, apply_ite (algebraMap A Q), map_zero]
  obtain ⟨t', ht⟩ : ∃ t' : Half u × ι → (u.K.fixingSubgroup → ι → A) →ₗ[A] Q, ∀ j b, t' j b = t (fun g i => algebraMap A Q (b g i)) j :=
    ⟨fun j => LinearMap.proj j ∘ₗ t.restrictScalars A ∘ₗ ((Algebra.linearMap A Q).compLeft ι).compLeft _, fun _ _ => rfl⟩
  have ht' (j b) : t' j (atU u z b) = t (atU u z (up b)) j := ht ..
  have := CramerClasses.vanish h root hz hm s0 e 𝓖 t' (fun j i => by rw [ht', tm, Pi.single_apply]; split <;> simp [one])
    (fun j l => Set.mem_of_eq_of_mem ((ht ..).trans (congrFun (t0 _ fun i => of_cycle cyc' i l) j)) 𝓖.zero_mem) fun q adm => ?_
  · obtain ⟨s, ne, k⟩ := this
    obtain ⟨n, δ, y, L, δ0, gen⟩ := exists_gens (A := A) h.isRep (h.reg u)
    refine ⟨fun j => ∑ l, .single (y l) ((L l).val (atU u z (m j))), fun x => ⟨s * δ, by simp [ne, δ0], _, k _ (isContCocycle_tensor_map (A := Λ) x.2 (Algebra.linearMap Λ A)), fun i => ?_⟩⟩
    rw [show (c' u i).on _ _ x = _ from eq _ i, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrArg ((formValueLinear (c' u i)).restrictScalars A ∘ₗ ((Algebra.linearMap A Q).compLeft ι).compLeft _) (gen _ (isContCocycle_atU hz (hm j)))
    simp only [map_sum, map_smul, Finsupp.linearCombination_single] at this ⊢
    rw [← smul_mul_smul_comm, ht]; exact congrArg₂ _ rfl this.symm
  obtain ⟨v, ℓ, w, fix, hℓ, ne, gr, mem⟩ := good q adm
  obtain ⟨b, hb, b0, (res : _ = MC.xi f ρ T c • v)⟩ := exists_res h.isRep hz cyc adm.deep adm.out fix
  obtain ⟨b', hb', b0', res', val⟩ := IsGreen.atBase h.isRep hz cyc' adm.deep adm.out gr
  refine ⟨b, hb, b0, by rw [res, mulVec_smul]; exact congrArg _ fix, ℓ, hℓ, by simp [res, s0, ne], ?_⟩
  have lev (j) := (level_iff B h.isRep hz adm.deep adm.out).1 (hm j)
  have key := CramerClasses.eq_zero (b := ∑ j, t (atU u z (up b)) j • up (m j) - (up b - algebraMap A Q (MC.xi f ρ T c) • b')) h.isRep hz cyc' unit
    ((level_iff B h.isRep hz adm.deep adm.out).2 ⟨(syms Q ρ _ _).sub_mem (sum_mem fun j _ => Submodule.smul_mem _ _ (hup (lev j).1))
      (sub_mem (hup hb) (Submodule.smul_mem _ _ hb')), by ext; simp [up, (lev _).2, res, res', -algebraMap_smul]⟩) <| by
    ext ⟨w, i⟩
    simp only [map_sub, map_sum, map_smul, b0', smul_zero, sub_zero, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
    obtain rfl | ne := eq_or_ne w u
    · exact sub_eq_zero.2 (eq _ i).symm
    · have k (b) : vals z c' (up b) ⟨w, i⟩ = algebraMap A Q (vals z c b ⟨w, i⟩) := (congrArg (fun d : _ → Form _ ι Q => (d i).val _) (off w ne)).trans (vals_map _ ⟨w, i⟩)
      simp [k, e, ne, b0]
  have k (b x) : (algebraMap A Q ∘ ℓ) ⬝ᵥ up b x = (ℓ ⬝ᵥ b x) • 1 := ((algebraMap A Q).map_dotProduct ..).symm.trans (Algebra.algebraMap_eq_smul_one _)
  specialize val (algebraMap A Q ∘ ℓ) (funext fun i => ((algebraMap A Q).map_vecMul ..).symm.trans (congrArg (algebraMap A Q) (congrFun hℓ i)))
  have := congrArg (fun b : _ → ι → Q => (algebraMap A Q ∘ ℓ) ⬝ᵥ b (z, frob q • z)) (sub_eq_zero.1 key)
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, dotProduct_sum, dotProduct_sub, dotProduct_smul, k, val, algebraMap_smul, smul_eq_mul, mul_smul_one] at this
  simp only [ht', this]; exact sub_mem (𝓖.smul_mem _ one) (𝓖.smul_mem _ mem)

end ArtinAllFields.EF.MC.GreenLemmaOverField
