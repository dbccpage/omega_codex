import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaCorrespondence
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.GeneralTransfer
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
noncomputable section
open scoped Classical
open Matrix
namespace ArtinAllFields.Cx.Side
open Ch Lc
open scoped Tr
variable {p N : ℕ} [Fact p.Prime] {K R R' W W' M : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] [AddCommGroup W] [Module R W]
  [AddCommGroup W'] [Module R' W'] [AddCommGroup M] [Module R M] {X : Side p K} {S T T' : Set (Pl K)} {χ : Kˣ →* R} {U₁ U₂ : Subgroup (GA K N)}
  {Φ Φ' : Mat K N N → R} {c : Ker N N K R} {la la' : (Af K)ˣ → R} {Ψ₁ Ψ₂ : OrdinaryCoefficientSystem N K R W} {f : GA K N → W} {s : List (SubspaceFlagVertex K N)}

theorem IsTr.compare {N₁ N₂ g} [NeZero N₁] [NeZero N₂] {Γ J B : Type} [Group Γ] [AddCommGroup B] [Module R B] {σ : Shape N₁ N₂ K R} {Ψ : Sys R Γ J B}
    {𝒮 q π k ℓ c} {Ψ₁ : OrdinaryCoefficientSystem N₁ K R W} {Ψ₁' : OrdinaryCoefficientSystem N₁ K R' W'} (h : X.IsTr σ 𝒮 Ψ q π k ℓ Ψ₁) (hc : (X.site' σ).IsCochain c) {s b} (m : b ∈ Ψ.sub s)
    {φ : R →+* R'} {F : Ψ₁.Ch →ₛₗ[φ] Ψ₁'.Ch} (θ : (GA K N₁ → W) → GA K N₁ → W') (hF : ∀ s, ∀ a ∈ Ψ₁.sub s, F (Ψ₁.of s a) = Ψ₁'.of s (θ a)) {c' : Ker N₁ N₂ K R'} {x}
    (e : ∀ u ⊆ s, ∀ t r, Ch.Pl.SimplexLiesOnProduct t s r → Ch.Pl.coef (X.fund N₁ N₂) ℓ (k b) u t ∈ (X.correspondenceSystemOf σ 𝒮 Ψ q π Ψ₁).sub r → ∀ r' ⊆ r,
      θ (push c (r'.map (Prod.map id π)) (Ch.Pl.coef (X.fund N₁ N₂) ℓ (k b) u t)) = push c' (r'.map (Prod.map id π)) (Ch.Pl.coef (X.fund N₁ N₂) ℓ x u t)) :
    F (X.transfer g c π ℓ Ψ₁.of s (k b)) = X.transfer g c' π ℓ Ψ₁'.of s x := by
  rw [transfer_eq_pull, transfer_eq_pull, h.pull.map_pull (X.isFund N₁ N₂).1 m F fun r => (((h.isCap hc).isCo h.valid h.target Ψ₁.isCo_of).lin r).zero]
  conv_lhs => rw [← List.map_id s]
  refine Fib.pull_eq_of_coef id fun u hu t r o => ?_
  have mem := (Ch.Pl.coef_sub h.pull (X.isFund N₁ N₂).1 m hu o).1
  simp only [Prod.map_id, List.map_id, cup]
  obtain z | ⟨n, l⟩ := CapAux.faces g r
  · rw [z]; simp
  rw [hF _ _ ((h.isCap hc).mem_take h.target mem n (List.Subset.refl _) l), e u hu t r o mem _ (List.drop_subset _ _)]

theorem IsPair'.cases_eq (k : X.IsPair' S T U₁ U₂ Ψ₂ Ψ₁) : (∃ π A, X.IsSupp T A ∧ Ψ₂ = X.sys (coef S U₂ π) A) ∨
    ∃ π A₀ A, X.IsSupp T A₀ ∧ X.IsSupp T A ∧ Ψ₂ = X.rel (coef S U₂ π) A₀ A := by
  obtain ⟨π, A, hA⟩ | ⟨π, A₀, A, h₀, hA⟩ := k
  exacts [.inl ⟨π, A, hA, rfl⟩, .inr ⟨π, A₀, A, h₀, hA, rfl⟩]

theorem IsPair'.mem (k : X.IsPair' S T U₁ U₂ Ψ₂ Ψ₁) (m : f ∈ Ψ₂.sub s) : ∃ π : Submodule R _, f ∈ coef S U₂ π := by
  cases k
  exacts [⟨_, m⟩, ⟨_, m.1⟩]

variable [Algebra ℤ_[p] R] [Algebra ℤ_[p] R']

theorem _root_.ArtinAllFields.Cx.Tr.ringHom_map_ori_of_isNilpotent {N₁ N₂} (nil : IsNilpotent (p : R)) (φ : R →+* R') (a : GA K N₁) (b : GA K N₂) : φ (X.orientationGenerator R a b) = X.orientationGenerator R' a b := by
  suffices ∀ x : ℤ_[p], φ (algebraMap _ _ x) = algebraMap _ _ x from this _
  intro x
  obtain ⟨n, z⟩ := nil
  have z' : (p : R') ^ n = 0 := by simpa using congrArg φ z
  obtain ⟨y, e⟩ := Ideal.mem_span_singleton.1 (x.appr_spec n)
  rw [eq_add_of_sub_eq e]; simp [z, z']

theorem IsZetaDatum.toZ' (h : X.IsZetaDatum S U₁ U₂ Φ c la) : X.IsGeneralZetaKernel S S 1 U₁ U₂ Φ c la := by
  refine ⟨⟨h.lev, h.nil, h.lv₁, h.lv₂, h.smooth, h.compact, h.inv, h.cls.smooth, by simp [h.cls.princ], h.cls.unram⟩, subset_rfl,
    ⟨h.ker.nil, fun s a => (h.ker.dist s a).mono (Set.subset_univ _), fun s U a t d => h.ker.supp s U a t.univ ?_, ?_⟩, h.ker.deg,
    fun s U a t => h.ker.closed s U a t.univ⟩
  · obtain ⟨L, -, r⟩ := Tr.exists_lift (N := N) h.lev.finite
    exact Set.disjoint_left.2 fun y m st => Set.disjoint_left.1 d m fun F sh =>
      have : X.Stable S F y := fun v _ => st F sh v trivial
      ⟨(r ⟨y, t.sub m⟩).finrank_eq X h.lev this, this⟩
  · rintro _ ⟨γ, rfl⟩ s U a t
    simpa [zetaShape] using h.ker.sym _ ⟨γ, rfl⟩ s U a t.univ

namespace IsGeneralZetaKernel
variable (h : X.IsGeneralZetaKernel S T χ U₁ U₂ Φ c la)
include h

protected theorem map (φ : R →+* R') : X.IsGeneralZetaKernel S T (φ.toMonoidHom.comp χ) U₁ U₂ (φ ∘ Φ) (φ ∘ c ·) (φ ∘ la) := by
  refine ⟨⟨h.lev, by simpa using h.nil.map φ, h.lv₁, h.lv₂, h.smooth.comp φ, h.compact.comp_left φ.map_zero, by simp +contextual [h.inv], h.lambda_isLocallyConstant.comp φ,
    by simp [h.lambda_mul_principal], by simp +contextual [h.lambda_unramified]⟩, h.le, ⟨by simp [h.ker.nil], fun s a => (h.ker.dist s a).map φ.toAddMonoidHom,
    fun s U a t d => by simp [h.ker.supp s U a t d], ?_⟩, fun s l => by simp [h.ker.deg s l],
    fun s U a t => by simpa [ArtinSoluble.Z.K.map_cob] using congrArg φ (h.ker.closed s U a t)⟩
  rintro _ ⟨γ, rfl⟩ s U a t
  simpa [zetaShape, Tr.ringHom_map_ori_of_isNilpotent h.nil] using congrArg φ (h.ker.sym _ ⟨γ, rfl⟩ s U a t)

theorem isTransfer {A} {π : Submodule R (GA K N → W)} (hA : X.IsSupp T A) :
    X.IsTransfer' (X.zetaShape N S T χ) A (coef S U₁ π) (X.sys (coef S U₂ π) A) (.id _) id (X.zetaKernel S U₂ Φ la) (X.zetaLattice S U₁) := h.1.isTransfer X h.le hA

variable (k : X.IsPair' S T U₁ U₂ Ψ₂ Ψ₁)
include k

theorem isTr : X.IsTr (X.zetaShape N S T χ) ⊤ Ψ₂ (.id _) id (X.zetaKernel S U₂ Φ la) (X.zetaLattice S U₁) Ψ₁ := by
  obtain ⟨π, A, hA⟩ | ⟨π, A₀, A, h₀, hA⟩ := k
  · exact (h.isTransfer hA).isTr.top
  · exact ((h.isTransfer (π := π) hA).isTr.diff (h.isTransfer (π := π) h₀).isTr).top

theorem isPull : (fib K N N).IsPull X.latAct X.good Ψ₂ (X.correspondenceSystemOf (X.zetaShape N S T χ) ⊤ Ψ₂ (.id _) id Ψ₁) X.mv (X.zetaKernel S U₂ Φ la) (X.zetaLattice S U₁) :=
  (h.isTr k).pull

theorem isCocycle : (X.correspondenceSystemOf (X.zetaShape N S T χ) ⊤ Ψ₂ (.id _) id Ψ₁).IsCocycle Ψ₁ Prod.fst forget (dimX K N) (push c) := by
  simpa only [Prod.map_id, List.map_id] using (h.isTr k).isCocycle h.ker

theorem carry_mem (m : f ∈ Ψ₂.sub s) {r : List (FibreVertex₂ K N × SubspaceFlagVertex K N)} {y} (ok : (fib K N N).ok (r.map Prod.fst)) (le : List.map Prod.snd r ⊆ s) (hy : y ∈ Tr.supp X (X.zetaShape N S T χ) id r)
    {x a₀ : GA K N} (rel : Tr.Rel S (y * a₀.val) x) : Tr.carry S U₁ f x a₀ ∈ Ψ₁.sub (r.map forget) := by
  obtain _ | ⟨π, A₀, A, h₀, hA⟩ := k
  · exact Tr.carry_mem h.lv₁ m _ _
  refine ⟨Tr.carry_mem h.lv₁ m.1 _ _, mem_vanish.2 fun a ha => ite_eq_right_iff.2 fun _ => m.2 _
    (Tr.Rel.alive (y := y) (a := a) X ?_ h.le h₀ fun G sh => Tr.partner ha hy ok le G sh (Tr.isShape_z X S T χ))⟩
  have := rel.mul (a₀⁻¹ * a)
  rw [mul_assoc, ← Units.val_mul, mul_inv_cancel_left] at this
  exact this.congr (by simp [part_part])

theorem push_natural {Ψ₁' Ψ₂' : OrdinaryCoefficientSystem N K R M} (k' : X.IsPair' S T U₁ U₂ Ψ₂' Ψ₁') (le : T' ⊆ S) {φ} (m₁ : Ψ₁.IsMap Ψ₁' id id (locOp T' φ))
    (m : f ∈ Ψ₂.sub s) (m' : locOp T' φ f ∈ Ψ₂'.sub s) (n : Pt N N K → ℤ) (hn : ∀ a x y, n (a * part T' x, y) = n (a, y))
    {r t : List (FibreVertex₂ K N × SubspaceFlagVertex K N)} (ne : r ≠ []) (ok : (fib K N N).ok (r.map Prod.fst)) (sub : r.map Prod.snd ⊆ s) (ht : t ⊆ r)
    (mem : (fun z => n z • X.zetaKernel S U₂ Φ la f z) ∈ (X.correspondenceSystemOf (X.zetaShape N S T χ) ⊤ Ψ₂ (.id _) id Ψ₁).sub r)
    (mem' : (fun z => n z • X.zetaKernel S U₂ Φ la (locOp T' φ f) z) ∈ (X.correspondenceSystemOf (X.zetaShape N S T χ) ⊤ Ψ₂' (.id _) id Ψ₁').sub r) :
    locOp T' φ (push c t fun z => n z • X.zetaKernel S U₂ Φ la f z) = push c t fun z => n z • X.zetaKernel S U₂ Φ la (locOp T' φ f) z := by
  let L := (m₁.lin (r.map forget) (by simpa)).lm
  have s₁ := (Tr.mem_testsOn_iff_isSch.1 mem.1).1
  have s₂ := (Tr.mem_testsOn_iff_isSch.1 mem'.1).1
  suffices key : ∀ y ∈ Tr.supp X (X.zetaShape N S T χ) id r,
      locOp T' φ (fun a => n (a, y) • X.zetaKernel S U₂ Φ la f (a, y)) = fun a => n (a, y) • X.zetaKernel S U₂ Φ la (locOp T' φ f) (a, y) by
    obtain ⟨x, e⟩ := Tr.integ_mem_of_supp h.ker.1 (s₁.pair s₂) (M := LinearMap.range ((Submodule.subtype _).prod L)) (t := t.map pairUp) fun y hy =>
      have hy : y ∈ Tr.supp X (X.zetaShape N S T χ) id r := Tr.supp_mono ht (by simpa [Tr.supp] using hy)
      ⟨⟨_, mem.2 y hy⟩, Prod.ext rfl (key y hy)⟩
    have a := integ_map (h.ker.dist (t.map pairUp) trivial) (s₁.pair s₂) (LinearMap.fst R _ _)
    have b := integ_map (h.ker.dist (t.map pairUp) trivial) (s₁.pair s₂) (LinearMap.snd R _ _)
    rw [← e] at a b
    rw [Tr.push_eq h.ker.1 (by exact s₁), Tr.push_eq h.ker.1 (by exact s₂)]
    exact (congrArg _ a).trans b.symm
  intro y hy
  obtain no | ⟨g, hg⟩ := em' (∃ g, Tr.Rel S y g)
  · simp only [Tr.zker_eq_zero_of_not_rel X no, smul_zero]; exact L.map_zero
  obtain ⟨π, hf⟩ := k.mem m
  obtain ⟨π', hf'⟩ := k'.mem m'
  obtain ⟨ι, _, o, reps⟩ := Tr.exists_reps₂ h.lv₂ hf hf'
  ext a
  let v (i) : Ψ₁.sub (r.map forget) := ⟨_, h.carry_mem k m ok sub hy (x := mix S (g * a, o i)) ((hg.mul a).congr (by simp))⟩
  have hv (i) : L (v i) a = locOp T' φ f (mix S (g * a, o i)) :=
    congrArg φ (by simp [v, Tr.carry, Tr.part_mem_off le, part_part, Set.inter_eq_right.2 le])
  trans L (n (a, y) • ∑ i, Tr.wt X S Φ la a y (mix S (g * a, o i)) • v i) a
  · refine congrArg φ (funext fun x => ?_)
    simp only [Submodule.coe_smul_of_tower, Submodule.coe_sum, Pi.smul_apply, v, Tr.sum_carry_eq_ite_zker X h.1 hf (reps.mono (by simp +contextual)) hg,
      inv_mul_cancel_left, Tr.part_mem_off le, if_true, hn]
  · simp only [map_zsmul, map_sum, map_smul, Pi.smul_apply, Finset.sum_apply, hv, Tr.zetaKernel_eq_sum X h.1 hf' (reps.mono (by simp)) hg]

variable [NeZero N]

theorem isCo {η : _ → _ → M} (hη : Ψ₁.IsCo η) :
    Ψ₂.IsCo (X.zetaCo S U₁ U₂ Φ c la η) ∧ Ψ₂.desc (X.zetaCo S U₁ U₂ Φ c la η) = Ψ₁.desc η ∘ₗ X.zetaGen S U₁ U₂ Φ c la Ψ₂ Ψ₁ :=
  ⟨(h.isTr k).isCo h.ker.1 hη, (h.isTr k).desc_eq h.ker.1 hη⟩

theorem of (m : f ∈ Ψ₂.sub s) : X.zetaGen S U₁ U₂ Φ c la Ψ₂ Ψ₁ (Ψ₂.of s f) = X.transfer (dimX K N) c id (X.zetaLattice S U₁) Ψ₁.of s (X.zetaKernel S U₂ Φ la f) :=
  (h.isCo k Ψ₁.isCo_of).1.desc_of m

theorem isHom : IsHom 0 (X.zetaGen S U₁ U₂ Φ c la Ψ₂ Ψ₁) := ((h.isTr k).isHom h.ker).cast (sub_self _)

theorem comb {Φ'' la''} (h' : X.IsGeneralZetaKernel S T χ U₁ U₂ Φ' c la') (h'' : X.IsGeneralZetaKernel S T χ U₁ U₂ Φ'' c la'') (r : R) (e : ∀ x y, la'' x * Φ'' y = r * (la x * Φ y) + la' x * Φ' y) :
    X.zetaGen S U₁ U₂ Φ'' c la'' Ψ₂ Ψ₁ = r • X.zetaGen S U₁ U₂ Φ c la Ψ₂ Ψ₁ + X.zetaGen S U₁ U₂ Φ' c la' Ψ₂ Ψ₁ := Sys.hom_ext fun s _ f m => by
  have t := h.isTr k
  have lin := Fib.pull_lin (𝔉 := fib K N N) (f := X.fund N N) (ℓ := X.zetaLattice S U₁) (D := dimX K N) ((t.isCocycle h.ker).1.isCo t.valid t.target Ψ₁.isCo_of).lin s
  have a := t.pull.pullable (X.isFund N N).1 m
  rw [LinearMap.add_apply, LinearMap.smul_apply, h.of k m, h'.of k m, h''.of k m, transfer_eq_pull, ← lin.smul r _ a,
    ← lin.add _ (Submodule.smul_mem _ r a) _ ((h'.isTr k).pull.pullable (X.isFund N N).1 m)]
  refine congrArg _ (funext fun ⟨a, y⟩ => ?_)
  obtain no | ⟨g, hg⟩ := em' (∃ g, Tr.Rel S y g)
  · simp [Tr.zker_eq_zero_of_not_rel X no]
  obtain ⟨π, hf⟩ := k.mem m
  obtain ⟨ι, _, o, q⟩ := Tr.exists_reps h.lv₂ hf
  simp only [Pi.add_apply, Pi.smul_apply, Tr.zetaKernel_eq_sum X h.1 hf q hg, Tr.zetaKernel_eq_sum X h'.1 hf q hg, Tr.zetaKernel_eq_sum X h''.1 hf q hg, Finset.smul_sum, ← Finset.sum_add_distrib, Tr.wt]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_right_comm, e]; module

theorem linear (h' : X.IsGeneralZetaKernel S T χ U₁ U₂ Φ' c la') (r : R) :
    let Z := fun Φ la => X.zetaGen S U₁ U₂ Φ c la Ψ₂ Ψ₁
    Z Φ (r • la + la') = r • Z Φ la + Z Φ la' ∧ Z (r • Φ + Φ') la = r • Z Φ la + Z Φ' la :=
  ⟨h.comb k { h' with smooth := h.smooth, compact := h.compact, inv := h.inv }
    { h with
      lambda_isLocallyConstant := (h.lambda_isLocallyConstant.comp (r * ·)).add h'.lambda_isLocallyConstant
      lambda_mul_principal := fun x u => by simp [h.lambda_mul_principal, h'.lambda_mul_principal]; ring
      lambda_unramified := by simp +contextual [h.lambda_unramified, h'.lambda_unramified] } r fun _ _ => by simp; ring,
   h.comb k { h with smooth := h'.smooth, compact := h'.compact, inv := h'.inv }
    { h with
      smooth := (h.smooth.comp (r * ·)).add h'.smooth
      compact := (h.compact.comp_left (g := (r * ·)) (mul_zero r)).add h'.compact
      inv := by simp +contextual [h.inv, h'.inv] } r fun _ _ => by simp; ring⟩

theorem natural {Ψ₁' Ψ₂' : OrdinaryCoefficientSystem N K R M} (k' : X.IsPair' S T U₁ U₂ Ψ₂' Ψ₁') (le : T' ⊆ S) {φ}
    (m₂ : Ψ₂.IsMap Ψ₂' id id (locOp T' φ)) (m₁ : Ψ₁.IsMap Ψ₁' id id (locOp T' φ)) :
    X.zetaGen S U₁ U₂ Φ c la Ψ₂' Ψ₁' ∘ₗ Ψ₂.map _ id (locOp T' φ) = Ψ₁.map _ id (locOp T' φ) ∘ₗ X.zetaGen S U₁ U₂ Φ c la Ψ₂ Ψ₁ := Sys.hom_ext fun s ne f m => by
  have m' := m₂.sub s ne f m
  have fam := (X.isFund N N).1
  rw [List.map_id] at m'
  rw [LinearMap.comp_apply, LinearMap.comp_apply, m₂.map_of m, List.map_id, h.of k m, h.of k' m']
  refine ((h.isTr k).compare h.ker.1 m (locOp T' φ) (fun s a m => by rw [m₁.map_of m, List.map_id]) fun u hu t r o mem r' hr => ?_).symm
  by_cases ok : (fib K N N).ok t
  · exact h.push_natural k k' le m₁ m m' (fun z => X.fund N N (u.map (X.zetaLattice S U₁ · z)) t)
      (by simp [zetaLattice, part_part, (disjoint_compl_left.mono_right le).inter_eq]) o.1 (fam.valid.admissibleAnti₂ o.2.1 ok) o.2.2 (by simpa) mem
      (Ch.Pl.coef_sub (h.isPull k') fam m' hu o).1
  have z {W : Type} [AddCommGroup W] [Module R W] {Ψ₂ Ψ₁ : OrdinaryCoefficientSystem N K R W} (k : X.IsPair' S T U₁ U₂ Ψ₂ Ψ₁) {f} (m : f ∈ Ψ₂.sub s) (r) :
      push c r (Ch.Pl.coef (X.fund N N) (X.zetaLattice S U₁) (X.zetaKernel S U₂ Φ la f) u t) = 0 := by
    have : Ch.Pl.coef (X.fund N N) (X.zetaLattice S U₁) (X.zetaKernel S U₂ Φ la f) u t = 0 := not_not.1 fun n =>
      let ⟨_, a, b⟩ := Ch.Pl.coef_ne n; ok (Ch.Pl.coef_supp (h.isPull k) fam m hu a b).2.2
    rw [this]
    exact funext fun _ => integ_zero (h.ker.dist _ trivial).empty
  rw [z k m, z k' m', (m₂.lin s ne).zero]

theorem pointwise {φ : R →+* R'} {χ' Φ' la'} {Ψ₁' Ψ₂' : OrdinaryCoefficientSystem N K R' W'} (h' : X.IsGeneralZetaKernel S T χ' U₁ U₂ Φ' (φ ∘ c ·) la') (k' : X.IsPair' S T U₁ U₂ Ψ₂' Ψ₁')
    (w : GA K N → W →ₛₗ[φ] W') {F : Ψ₁.Ch →ₛₗ[φ] Ψ₁'.Ch} (hF : ∀ s, ∀ f ∈ Ψ₁.sub s, F (Ψ₁.of s f) = Ψ₁'.of s fun a => w a (f a))
    (m : f ∈ Ψ₂.sub s) (m' : (fun a => w a (f a)) ∈ Ψ₂'.sub s) (e : ∀ a y x v, w a (Tr.wt X S Φ la a y x • v) = Tr.wt X S Φ' la' a y x • w x v) :
    X.zetaGen S U₁ U₂ Φ' (φ ∘ c ·) la' Ψ₂' Ψ₁' (Ψ₂'.of s fun a => w a (f a)) = F (X.zetaGen S U₁ U₂ Φ c la Ψ₂ Ψ₁ (Ψ₂.of s f)) := by
  rw [h.of k m, h'.of k' m']
  refine ((h.isTr k).compare h.ker.1 m _ hF fun u _ t r _ mem r' _ => funext fun a => ?_).symm
  refine (integ_mapₛₗ (h.ker.dist _ trivial) ((Tr.mem_testsOn_iff_isSch.1 mem.1).1.comp (· a) rfl) (w a)).symm.trans (congrArg _ (funext fun y => ?_))
  obtain no | ⟨g, hg⟩ := em' (∃ g, Tr.Rel S y g)
  · simp [Ch.Pl.coef, Tr.zker_eq_zero_of_not_rel X no]
  obtain ⟨π, hf⟩ := k.mem m
  obtain ⟨π', hf'⟩ := k'.mem m'
  obtain ⟨ι, _, o, q⟩ := Tr.exists_reps h.lv₂ hf
  simp only [Ch.Pl.coef, Tr.zetaKernel_eq_sum X h.1 hf q hg, Tr.zetaKernel_eq_sum X h'.1 hf' (q.mono (by simp +contextual)) hg, map_zsmul, map_sum, e]

theorem change {Ψ₁' Ψ₂' : OrdinaryCoefficientSystem N K R' W'} (k' : X.IsPair' S T U₁ U₂ Ψ₂' Ψ₁') {φ : R →+* R'} {w : W →ₛₗ[φ] W'} (m₂ : IsChange w Ψ₂ Ψ₂') (m₁ : IsChange w Ψ₁ Ψ₁') (x) :
    X.zetaGen S U₁ U₂ (φ ∘ Φ) (φ ∘ c ·) (φ ∘ la) Ψ₂' Ψ₁' (Cx.change w Ψ₂ _ x) = Cx.change w Ψ₁ _ (X.zetaGen S U₁ U₂ Φ c la Ψ₂ Ψ₁ x) := by
  induction x using Sys.Ch.ind with
  | add x y a b => simp only [map_add, a, b]
  | of s f m =>
    rw [m₂.of m]
    exact h.pointwise k (h.map φ) k' (fun _ => w) (fun _ _ => m₁.of) m (m₂.sub s f m) (by simp [Tr.wt, Tr.ringHom_map_ori_of_isNilpotent h.nil])

theorem twist {Ψ₁' Ψ₂' : OrdinaryCoefficientSystem N K R W} (k' : X.IsPair' S T U₁ U₂ Ψ₂' Ψ₁') {ψ : (Af K)ˣ →* R} (hψ : IsClassFn S ψ)
    (m₂ : Ψ₂.IsMap Ψ₂' id id (X.twist ψ)) (m₁ : Ψ₁.IsMap Ψ₁' id id (X.twist ψ)) :
    X.zetaGen S U₁ U₂ Φ c (la * ψ) Ψ₂' Ψ₁' ∘ₗ Ψ₂.map _ id (X.twist ψ) = Ψ₁.map _ id (X.twist ψ) ∘ₗ X.zetaGen S U₁ U₂ Φ c la Ψ₂ Ψ₁ := Sys.hom_ext fun s ne f m => by
  have m' := m₂.sub s ne f m
  have h' : X.IsGeneralZetaKernel S T χ U₁ U₂ Φ c (la * ψ) := { h with
    lambda_isLocallyConstant := h.lambda_isLocallyConstant.mul hψ.smooth
    lambda_mul_principal := fun x u => by simp only [Pi.mul_apply, h.lambda_mul_principal, hψ.princ, mul_assoc]
    lambda_unramified := fun x u m => by simp only [Pi.mul_apply, h.lambda_unramified x u m, hψ.unram x u m] }
  rw [List.map_id] at m'
  rw [LinearMap.comp_apply, LinearMap.comp_apply, m₂.map_of m, List.map_id]
  refine h.pointwise k (φ := .id R) h' k' (fun a => ψ (X.cls a) • .id) (fun s f m => by rw [m₁.map_of m, List.map_id]; rfl) m m' fun a y x v => ?_
  have : ψ (X.cls a) = ψ (X.cls a / X.cls x) * ψ (X.cls x) := by rw [← map_mul, div_mul_cancel]
  simp only [Tr.wt, LinearMap.smul_apply, LinearMap.id_apply, Pi.mul_apply, this]
  module
end ArtinAllFields.Cx.Side.IsGeneralZetaKernel
