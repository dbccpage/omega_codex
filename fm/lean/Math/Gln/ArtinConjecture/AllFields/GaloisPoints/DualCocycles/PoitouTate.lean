import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.PoitouTate
noncomputable section
namespace ArtinAllFields.Gal.Det
open ArtinSoluble ArtinSoluble.CA ArtinSoluble.Tate IsLocalRing Module Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {A k V W : Type} [CommRing A] [Field k] [Algebra A k]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W] {S T : F.Lev} {w : F.Prime}

theorem finrank_le_ker (f : V →ₗ[k] W) (N : Submodule k W) [FiniteDimensional k N] (h : ∀ v, f v ∈ N) :
    finrank k V ≤ finrank k N + finrank k (LinearMap.ker f) := by
  rw [← f.finrank_range_add_finrank_ker]
  exact Nat.add_le_add_right (Submodule.finrank_mono (by rintro _ ⟨v, rfl⟩; exact h v)) _

theorem exists_solution {ι : Type} (Q : Finset ι) (Φ : ι → W →ₗ[k] V →ₗ[k] k) (K : V →ₗ[k] k)
    (h : ∀ y, (∀ w ∈ Q, ∀ u, Φ w u y = 0) → K y = 0) : ∃ u : ι → W, (∀ w ∉ Q, u w = 0) ∧ ∀ y, ∑ w ∈ Q, Φ w (u w) y = K y := by
  classical
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (ι → W) →ₗ[k] V →ₗ[k] k, ∀ u y, Ψ u y = ∑ w ∈ Q, Φ w (u w) y := ⟨∑ w ∈ Q, Φ w ∘ₗ .proj w, by simp⟩
  obtain ⟨u, rfl⟩ : K ∈ LinearMap.range Ψ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range Ψ), Submodule.mem_dualAnnihilator]
    refine fun y hy => h y fun w hw u => ?_
    have := (Submodule.mem_dualCoannihilator _).1 hy _ ⟨Pi.single w u, rfl⟩
    rwa [hΨ, Finset.sum_eq_single_of_mem w hw fun v _ a => by simp [a], Pi.single_eq_same] at this
  exact ⟨fun w => if w ∈ Q then u w else 0, fun _ a => if_neg a, fun y => hΨ u y ▸ Finset.sum_congr rfl fun w a => by simp [a]⟩

theorem tau_off (h : Deep w) (hw : w ∉ S.primes) : tau w ∈ inertiaOff F.G S.set :=
  ⟨w.place, fun a => hw (S.mem_primes.2 a), h.marked.isTau.1.1⟩
theorem complex (F : Fld E) : TotallyComplex F.G := E.complex.mono F.le
theorem toD_of_mem_decomposition {g : F.G} (h : g ∈ Dec w) : (toD g : Loc F.G w.place) = ⟨g, h, g.2⟩ := dif_pos h
theorem toK_toD_tau (h : Deep w) : toK (toD (tau w) : Loc F.G w.place) = tau w := by rw [toD_of_mem_decomposition (tau_mem h.not_wild)]; rfl

section Mat
variable [IsCNL A] {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : MatRep F.G ι k} (hρ : ρ.IsRep A S.set)
include hρ

theorem pair_fresh (hw : Fresh w S) {x y} (hx : x ∈ ρ.localOneCocycles A w.place) (hy : y ∈ (ρ.tate A).cocycles A T.set) :
    pair A x (loc w.place y) = x (toD (tau w)) ⬝ᵥ y (frob w) - x (toD (frob w)) ⬝ᵥ (ρ.tate A).lin (frob w) (y (tau w)) := by
  obtain ⟨ψ⟩ := padicHom_nonempty (A := A) hρ.p_mem
  have nw := hw.deep.not_wild
  have o := tau_off hw.deep hw.notMem
  have : ψ (w.place.tame (tau w)) • _ = md A _ ((ρ.tate A) (tau w) *ᵥ y (frob w)) - md A _ ((ρ.tate A) (frob w) *ᵥ y (tau w)) :=
    (hρ.isTate w.place).pair_deep hx (loc_mem hy w.place) (τ := ⟨tau w, tau_mem nw, (tau w).2⟩)
      (φ := ⟨frob w, frob_mem w, (frob w).2⟩) hw.deep.marked (w.place.I_le_D.trans hw.split) ψ
  rw [(isTau_tau nw).2 (w.place.I_le_D.trans hw.split), (hρ.tate S.isLevel.2).unr _ o] at this
  simpa [md_eq_dotProduct, toD_of_mem_decomposition (tau_mem nw), toD_of_mem_decomposition (frob_mem w)] using this

theorem sum_fresh (l : S ≤ T) (hT : ∀ w ∈ T.primes \ S.primes, Fresh w S) {y} (hy : y ∈ (ρ.tate A).cocycles A T.set)
    (x : ∀ v : F.Prime, ρ.localOneCocycles A v.place) (hx : ∀ v ∈ S.primes, (x v).1 ∈ ρ.localOneCoboundaries v.place) :
    ∑ v : T.primes, pair A (x v).1 (loc v.1.place y) = ∑ w ∈ T.primes \ S.primes,
      ((x w).1 (toD (tau w)) ⬝ᵥ y (frob w) - (x w).1 (toD (frob w)) ⬝ᵥ (ρ.tate A).lin (frob w) (y (tau w))) := by
  rw [Finset.sum_coe_sort T.primes fun v => pair A (x v).1 (loc v.place y), ← Finset.sum_sdiff (primes_subset.2 l),
    Finset.sum_eq_zero (s := S.primes), add_zero]
  · exact Finset.sum_congr rfl fun w h => pair_fresh hρ (hT w h) (x w).2 hy
  · intro v h
    obtain ⟨a, e⟩ := hx v h
    rw [← e]
    exact (hρ.isTate _).pair_cobd a (loc_mem hy _)

theorem recip_mat (l : S ≤ T) (hT : ∀ w ∈ T.primes \ S.primes, Fresh w S) {h y} (hh : h ∈ ρ.cocycles A T.set)
    (hy : y ∈ (ρ.tate A).cocycles A S.set) (hx : ∀ v ∈ S.primes, ∃ m, ∀ g ∈ Dec v, h g = ρ.lin g m - m) :
    ∑ w ∈ T.primes \ S.primes, h (tau w) ⬝ᵥ y (frob w) = 0 := by
  have hy' : y ∈ (ρ.tate A).cocycles A T.set := MatRep.cocycles_mono l hy
  have := sum_fresh hρ l hT hy' (fun v => ⟨_, loc_mem hh v.place⟩) fun v a =>
    (hx v a).imp fun m e => funext fun g => (e (toK g) g.2.1).symm
  refine .trans (Finset.sum_congr rfl fun w a => ?_) (this.symm.trans (sum_pair (complex F) T.isLevel (isReps T) (hρ.mono l) hh hy'))
  simp only [loc, toK_toD_tau (hT w a).deep, hy.unr _ (tau_off (hT w a).deep (hT w a).notMem), map_zero, dotProduct_zero, sub_zero]

theorem local_aux (hw : Fresh w S) : ∃ f : ρ.localOneCocycles A w.place →ₗ[k] localInv ρ.lin w.place × (ι → k), Function.Injective f ∧
    (∀ x, (f x).1.1 = x.1 (toD (tau w)) ∧ (f x).2 = x.1 (toD (frob w))) ∧
    finrank k (localInv (ρ.tate A).lin w.place × (ι → k)) ≤ finrank k (ρ.localOneCocycles A w.place) := by
  have h1 : ρ.loc w.place (toD (tau w)) = 1 := (congrArg ρ (toK_toD_tau hw.deep)).trans (hρ.unr _ (tau_off hw.deep hw.notMem))
  have inv (x : ρ.localOneCocycles A w.place) : x.1 (toD (tau w)) ∈ localInv ρ.lin w.place := invariants_loc (ρ := ρ) w.place ▸ fun g => by
    have := congrArg x.1 (Subtype.ext (Place.IsDeep.commute hw.deep g.2 (toD (tau w)).2) : g * toD (tau w) = toD (tau w) * g)
    rw [x.2.mul, x.2.mul, MatRep.lin_apply _ (toD _), h1, one_mulVec] at this
    linear_combination this
  refine ⟨⟨⟨fun x => (⟨_, inv x⟩, x.1 (toD (frob w))), fun _ _ => rfl⟩, fun _ _ => rfl⟩,
    (injective_iff_map_eq_zero _).2 fun x e => Subtype.ext (funext fun g => ?_), fun _ => ⟨rfl, rfl⟩, ?_⟩
  · obtain ⟨a, ha, e⟩ := hw.deep.marked.toIsOver.D_le (H := x.2.zeros.map (Subgroup.subtype _))
      ((w.place.isClosed_D.inter F.K.isClosed).isClosedMap_subtype_val _ x.2.cont.isClosed_zero)
      ⟨toD (tau w), congrArg Subtype.val (congrArg Prod.fst e), congrArg Subtype.val (toD_of_mem_decomposition (tau_mem hw.deep.not_wild))⟩
      ⟨toD (frob w), congrArg Prod.snd e, congrArg Subtype.val (toD_of_mem_decomposition (frob_mem w))⟩ g.2
    exact (Subtype.ext e : a = g) ▸ ha
  · rw [(hρ.isTate w.place).finrank_contCocycles.2, invariants_loc]; simp [add_mul]

theorem exists_local (hw : Fresh w S) {t} (ht : ρ.lin (frob w) t = t) (u) :
    ∃ x : ρ.localOneCocycles A w.place, x.1 (toD (tau w)) = t ∧ x.1 (toD (frob w)) = u := by
  have inv : t ∈ localInv ρ.lin w.place := fun g hg => sub_eq_zero.1 <|
    (hρ.cobd t).eq_on_D (ρ.cocycles A S.set).zero_mem hw.deep.marked.toIsOver
      (by simp [hρ.unr _ (tau_off hw.deep hw.notMem)]) (sub_eq_zero.2 ht) hg
  obtain ⟨f, i, hf, l⟩ := local_aux hρ hw
  obtain ⟨f', i', -, l'⟩ := local_aux (hρ.tate S.isLevel.2) hw
  rw [MatRep.tate_tate] at l'
  have := (hρ.isTate w.place).finrank_contCocycles.1
  obtain ⟨x, e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ((LinearMap.finrank_le_finrank_of_injective i).antisymm
    (l'.trans ((LinearMap.finrank_le_finrank_of_injective i').trans l)))).1 i (⟨t, inv⟩, u)
  exact ⟨x, by rw [← (hf x).1, e], by rw [← (hf x).2, e]⟩

theorem lower_mat (hT : ∀ w ∈ T.primes \ S.primes, Fresh w S) {h} (hh : h ∈ ρ.cocycles A T.set)
    (h0 : ∀ w ∈ T.primes \ S.primes, h (tau w) = 0) : h ∈ ρ.cocycles A S.set := by
  refine ⟨hh.mul, hh.cont, fun g ⟨u, hu, hg⟩ => ?_⟩
  by_cases a : u ∈ T.set
  swap; · exact hh.unr g ⟨u, a, hg⟩
  have mem (S : F.Lev) : F.prime u ∈ S.primes ↔ u ∈ S.set := by
    rw [S.mem_primes, ← F.mover_smul]; exact S.isLevel.stable.smul_mem_iff (F.mover_mem u)
  have hw : F.prime u ∈ T.primes \ S.primes := by rw [Finset.mem_sdiff, mem, mem]; exact ⟨a, hu⟩
  have d := (hT _ hw).deep
  let c : F.G := ⟨_, F.mover_mem u⟩
  obtain ⟨x, (hx : h x = 0), e⟩ := d.marked.isTau.I_le d.1 (isClosed_map_subtype (H := hh.zeros) hh.cont.isClosed_zero) ⟨_, h0 _ hw, rfl⟩
    (show ↑(c * g * c⁻¹) ∈ (F.prime u).place.I ⊓ F.G from
      Subgroup.mem_inf.2 ⟨by rw [← F.mover_smul]; exact Place.conj_mem_I_smul.2 hg, (c * g * c⁻¹).2⟩)
  obtain rfl : x = c * g * c⁻¹ := Subtype.ext e
  rw [hh.conj c (by simp [hρ.unr g ⟨u, hu, hg⟩])] at hx
  rw [← ρ.lin.inv_self_apply c (h g), hx, map_zero]

theorem exists_mat (l : S ≤ T) (hT : ∀ w ∈ T.primes \ S.primes, Fresh w S) (t : F.Prime → ι → k) (ht : ∀ w, ρ.lin (frob w) (t w) = t w)
    (H : ∀ y ∈ (ρ.tate A).cocycles A S.set, ∑ w ∈ T.primes \ S.primes, t w ⬝ᵥ y (frob w) = 0) :
    ∃ h ∈ ρ.cocycles A T.set, (∀ v ∈ S.primes, ∃ m, ∀ g ∈ Dec v, h g = ρ.lin g m - m) ∧ ∀ w ∈ T.primes \ S.primes, h (tau w) = t w := by
  have := Selmer.finite_cocycles (complex F) T.isLevel ((hρ.tate S.isLevel.2).mono l)
  obtain ⟨u, -, hu⟩ := exists_solution (V := (ρ.tate A).cocycles A T.set) (T.primes \ S.primes)
    (fun w => (dotProductBilin k k).compl₂ ((ρ.tate A).lin (frob w) ∘ₗ .proj (tau w) ∘ₗ Submodule.subtype _))
    (∑ w ∈ T.primes \ S.primes, dotProductBilin k k (t w) ∘ₗ .proj (frob w) ∘ₗ Submodule.subtype _) fun y e => by
      rw [LinearMap.sum_apply]
      refine H y (lower_mat (hρ.tate S.isLevel.2) hT y.2 fun w hw => ?_)
      rw [← (ρ.tate A).lin.inv_self_apply (frob w) (y.1 _),
        dotProduct_eq_zero ((ρ.tate A).lin (frob w) (y.1 (tau w))) fun u => (dotProduct_comm ..).trans (e w hw u), map_zero]
  have (w : F.Prime) : ∃ x : ρ.localOneCocycles A w.place, (w ∈ S.primes → x.1 = 0) ∧
      (w ∈ T.primes \ S.primes → x.1 (toD (tau w)) = t w ∧ x.1 (toD (frob w)) = u w) := by
    by_cases a : w ∈ T.primes \ S.primes
    · exact (exists_local hρ (hT w a) (ht w) _).imp fun x e => ⟨fun b => absurd b (hT w a).notMem, fun _ => e⟩
    · exact ⟨0, fun _ => rfl, fun b => absurd b a⟩
  choose x x0 x1 using this
  choose x1 x2 using x1
  obtain ⟨h, hh, e⟩ := exists_global (complex F) T.isLevel (isReps T) (hρ.mono l) (fun v => x v.1) fun y hy => by
    refine (sum_fresh hρ l hT hy x fun v a => x0 v a ▸ zero_mem _).trans (.trans ?_ (sub_eq_zero.2 (hu ⟨y, hy⟩).symm))
    rw [LinearMap.sum_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w a => by rw [x1 w a, x2 w a]; rfl
  replace e (v) (a : v ∈ T.primes) : ∃ m, ∀ g, ρ.lin (toK g) m - m = (x v).1 g - h (toK g) := (e ⟨v, a⟩).imp fun _ => congrFun
  refine ⟨h, hh, fun v a => ?_, fun w a => ?_⟩
  · obtain ⟨m, e⟩ := e v (primes_subset.2 l a)
    rw [x0 v a] at e
    refine ⟨-m, fun g hg => ?_⟩
    have : ρ.lin g m - m = 0 - h g := e ⟨g, hg, g.2⟩
    rw [map_neg]; linear_combination this
  · obtain ⟨m, e⟩ := e w (Finset.sdiff_subset a)
    have := e (toD (tau w))
    rw [toK_toD_tau (hT w a).deep, x1 w a, MatRep.lin_apply, hρ.unr _ (tau_off (hT w a).deep (hT w a).notMem), one_mulVec] at this
    linear_combination this

theorem count_mat (h : V →ₗ[k] F.G → ι → k) (m : S.primes → V →ₗ[k] ι → k) (hh : ∀ a, h a ∈ ρ.cocycles A S.set)
    (hm : ∀ a (v : S.primes), ∀ g ∈ Dec v.1, h a g = ρ.lin g (m v a) - m v a) (inj : ∀ a, h a = 0 → (∀ v, m v a = 0) → a = 0) :
    finrank k V + F.d * Fintype.card ι ≤ finrank k ((ρ.tate A).cocycles A S.set) := by
  have := Selmer.finite_cocycles (complex F) S.isLevel hρ
  rw [Selmer.finrank_cocycles (complex F) S.isLevel (hρ.tate S.isLevel.2) (isReps S), MatRep.tate_tate, index_eq F,
    Nat.mul_div_cancel_left _ two_pos, ← finrank_pi_fintype]
  refine Nat.add_le_add_right ((finrank_le_ker h (ρ.selmerCocyclesTrivialOn A S.set S.set) fun a => ⟨hh a, ?_⟩).trans (Nat.add_le_add_left ?_ _)) _
  · exact (mem_trivialOn_iff (hh a) (isReps S)).2 fun v => ⟨m v a, funext fun g => (hm a v (toK g) g.2.1).symm⟩
  refine LinearMap.finrank_le_finrank_of_injective (f := .pi fun v => (m v ∘ₗ (LinearMap.ker h).subtype).codRestrict _ fun a g hg =>
    sub_eq_zero.1 ((hm a v g hg).symm.trans (congrFun a.2 g))) ?_
  exact (injective_iff_map_eq_zero _).2 fun a e => Subtype.ext (inj a a.2 fun v => congrArg Subtype.val (congrFun e v))

end Mat

variable {B : Type} [Ring B] [Algebra k B] [Algebra A B] (A) (X : F.G →* B) (S)

structure IsTan (H : F.G → B) : Prop where
  mul : ∀ g h, H (g * h) = H g * X h + X g * H h
  cont : IsCont A H
  unr : ∀ g ∈ inertiaOff F.G S.set, H g = 0
structure IsCo (D : F.G → B →ₗ[k] k) : Prop where
  mul : ∀ g h b, D (g * h) b = D g (X h * b) + D h (b * X g)
  cont : ∀ b, IsCont A fun g => D g b
  unr : ∀ g ∈ inertiaOff F.G S.set, D g = 0

variable (k) in
structure Adj where
  e : B ≃ₗ[k] Fin (finrank k B) → k
  ρ : MatRep F.G (Fin (finrank k B)) k
  isRep : ρ.IsRep A S.set
  act : ∀ g b, ρ.lin g (e b) = e (X g * b * X g⁻¹)
  char : (p : k) = 0

variable {A X S}
@[local simp] theorem X_inv (g) : X g * X g⁻¹ = 1 ∧ X g⁻¹ * X g = 1 := by simp [← map_mul]
@[local simp] theorem X_inv' (g b) : X g * (X g⁻¹ * b) = b ∧ X g⁻¹ * (X g * b) = b := by simp [← mul_assoc]

theorem nonempty_adj [IsScalarTower A k B] [FiniteDimensional k B] (hp : (p : k) = 0) (hc : IsCont A X)
    (hu : ∀ g ∈ inertiaOff F.G S.set, X g = 1) : Nonempty (Adj A k S X) := by
  have e := (finBasis k B).equivFun
  let π : F.G →* End k (Fin (finrank k B) → k) :=
    ⟨⟨fun g => e.toLinearMap ∘ₗ .mulLeftRight k (X g, X g⁻¹) ∘ₗ e.symm.toLinearMap, LinearMap.ext (by simp)⟩,
      fun g h => LinearMap.ext (by simp [mul_assoc])⟩
  have hπ (g v) : π g v = e (X g * e.symm v * X g⁻¹) := rfl
  clear_value π
  refine ⟨e, ⟨⟨fun g => (π g).toMatrix', by simp⟩, by simp [LinearMap.toMatrix'_mul]⟩,
    ⟨fun u => (u.map (algebraMap A k)).ne_zero (by simpa), fun i j => ?_, fun g h => ?_⟩, by simp [hπ], hp⟩
  · exact ((((hc.mul (.const (e.symm (Pi.single j 1)))).mul (hc.comp continuous_inv)).map (e.toLinearMap.restrictScalars A)).apply i).congr
      (by simp [hπ])
  · have : X g⁻¹ = 1 := by rw [← (X_inv (X := X) g).1, hu g h, one_mul]
    simp [show π g = 1 from LinearMap.ext (by simp [hπ, this, hu g h])]

namespace Adj
variable (a : Adj A k S X)
def Z : Type := (a.ρ.tate A).cocycles A S.set
instance : AddCommGroup a.Z := inferInstanceAs (AddCommGroup ((a.ρ.tate A).cocycles A S.set))
instance : Module k a.Z := inferInstanceAs (Module k ((a.ρ.tate A).cocycles A S.set))
instance [IsCNL A] : FiniteDimensional k a.Z := Selmer.finite_cocycles (complex F) S.isLevel (a.isRep.tate S.isLevel.2)
def val : a.Z →ₗ[k] F.G → Fin (finrank k B) → k := Submodule.subtype _
theorem val_mem (y) : IsContCocycle A (a.ρ.tate A).lin (inertiaOff F.G S.set) (a.val y) := y.2
def D (g : F.G) : a.Z →ₗ[k] B →ₗ[k] k := .mk₂ k (fun y b => a.e (X g * b) ⬝ᵥ a.val y g) (by simp) (by simp) (by simp [mul_add]) (by simp)
theorem D_apply (g y b) : a.D g y b = a.e (X g * b) ⬝ᵥ a.val y g := rfl
theorem D_inj {y} (h : ∀ g, a.D g y = 0) : y = 0 := Subtype.ext <| show a.val y = 0 from funext₂ fun g i => by
  simpa [D_apply] using LinearMap.congr_fun (h g) (X g⁻¹ * a.e.symm (Pi.single i 1))

def co : (F.G → B) →ₗ[k] F.G → Fin (finrank k B) → k := .pi fun g => a.e.toLinearMap ∘ₗ .mulRight k (X g⁻¹) ∘ₗ .proj g
theorem co_apply (H g) : a.co H g = a.e (H g * X g⁻¹) := rfl
theorem co_inner {H : F.G → B} {g m} (h : H g = m * X g - X g * m) : a.co H g = a.ρ.lin g (-a.e m) - -a.e m := by
  rw [co_apply, h, map_neg, a.act]; simp [sub_mul, mul_assoc]; abel

variable [IsScalarTower A k B] (hc : IsCont A X)
include hc
theorem isCo (y) : IsCo A S X fun g => a.D g y where
  mul g h b := by
    have : a.ρ.tate A g = (a.ρ g⁻¹)ᵀ := by rw [MatRep.tate_eq_dual a.char F.mu]; rfl
    simp only [D_apply]
    rw [(a.val_mem y).mul, dotProduct_add, MatRep.lin_apply, this, dotProduct_mulVec, vecMul_transpose, ← MatRep.lin_apply, a.act]
    simp [mul_assoc]
  cont b := IsCont.sum .univ fun i _ => (((hc.mul (.const b)).map (a.e.toLinearMap.restrictScalars A)).apply i).mul ((a.val_mem y).cont.apply i)
  unr g h := LinearMap.ext (by simp [D_apply, (a.val_mem y).unr g h])

theorem co_mem {H} (h : IsTan A T X H) : a.co H ∈ a.ρ.cocycles A T.set :=
  ⟨fun g g' => by simp only [co_apply, a.act, h.mul]; simp [add_mul, mul_assoc],
    (h.cont.mul (hc.comp continuous_inv)).map (a.e.toLinearMap.restrictScalars A), fun g hg => by simp [co_apply, h.unr g hg]⟩

variable [IsCNL A] (hu : ∀ g ∈ inertiaOff F.G S.set, X g = 1) (l : S ≤ T) (hT : ∀ w ∈ T.primes \ S.primes, Fresh w S)
include hu l hT

theorem exists_tan (ζ : F.Prime → B) (hζ : ∀ w b, ζ w * b = b * ζ w) (h : ∀ y, ∑ w ∈ T.primes \ S.primes, a.D (frob w) y (ζ w) = 0) :
    ∃ H, IsTan A T X H ∧ (∀ v ∈ S.primes, ∃ m, ∀ g ∈ Dec v, H g = m * X g - X g * m) ∧
      ∀ w ∈ T.primes \ S.primes, H (tau w) = X (frob w) * ζ w := by
  obtain ⟨h, hh, h1, h2⟩ := exists_mat a.isRep l hT (fun w => a.e (X (frob w) * ζ w))
    (fun w => by rw [a.act]; simp [mul_assoc, hζ]) fun y hy => h ⟨y, hy⟩
  have act (g v) : a.e.symm (a.ρ.lin g v) = X g * a.e.symm v * X g⁻¹ := a.e.injective (by rw [← a.act]; simp)
  refine ⟨fun g => a.e.symm (h g) * X g, ⟨fun g g' => ?_, (hh.cont.map (a.e.symm.toLinearMap.restrictScalars A)).mul hc,
    fun g hg => by simp [hh.unr g hg]⟩, fun v hv => ?_, fun w hw => by simp [h2 w hw, hu _ (tau_off (hT w hw).deep (hT w hw).notMem)]⟩
  · rw [hh.mul, map_add, act]; simp [add_mul, mul_assoc]
  · obtain ⟨m, e⟩ := h1 v hv
    refine ⟨-a.e.symm m, fun g hg => ?_⟩
    simp only [e g hg, map_sub, act]; simp [sub_mul, mul_assoc]; abel

theorem count [FiniteDimensional k W] (μ : F.Prime → W →ₗ[k] B) (H : V →ₗ[k] F.G → B) (M : S.primes → V →ₗ[k] B) (L : F.Prime → V →ₗ[k] W)
    (hH : ∀ x, IsTan A T X (H x)) (hM : ∀ x (v : S.primes), ∀ g ∈ Dec v.1, H x g = M v x * X g - X g * M v x)
    (hL : ∀ x, ∀ w ∈ T.primes \ S.primes, H x (tau w) = μ w (L w x))
    (inj : ∀ x, H x = 0 → (∀ v, M v x = 0) → (∀ w ∈ T.primes \ S.primes, L w x = 0) → x = 0) :
    ∃ N : Submodule k a.Z, (∀ y ∈ N, ∀ w ∈ T.primes \ S.primes, ∀ u b, μ w u = X (frob w) * b → a.D (frob w) y b = 0) ∧
      finrank k V + F.d * finrank k B ≤ finrank k N + (T.primes \ S.primes).card * finrank k W := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (↥(T.primes \ S.primes) → W) →ₗ[k] a.Z →ₗ[k] k, ∀ u y, Φ u y = ∑ w, a.e (μ w.1 (u w)) ⬝ᵥ a.val y (frob w.1) :=
    ⟨∑ w, (a.D (frob w.1)).flip ∘ₗ .mulLeft k (X (frob w.1)⁻¹) ∘ₗ μ w.1 ∘ₗ .proj w, by simp [D_apply]⟩
  have τ (x w) (hw : w ∈ T.primes \ S.primes) : a.co (H x) (tau w) = a.e (μ w (L w x)) := by
    have : X (tau w)⁻¹ = 1 := by rw [← (X_inv (X := X) (tau w)).1, hu _ (tau_off (hT w hw).deep (hT w hw).notMem), one_mul]
    rw [co_apply, hL x w hw, this, mul_one]
  refine ⟨LinearMap.ker Φ.flip, fun y hy w hw u b e => ?_, ?_⟩
  · have : Φ (Pi.single ⟨w, hw⟩ u) y = 0 := LinearMap.congr_fun hy _
    rwa [hΦ, Fintype.sum_eq_single ⟨w, hw⟩ fun v h => by simp [h], Pi.single_eq_same, e] at this
  let L' : V →ₗ[k] ↥(T.primes \ S.primes) → W := .pi fun w => L w.1
  have L0 (x : LinearMap.ker L') (w) (hw : w ∈ T.primes \ S.primes) : L w x = 0 := congrFun x.2 ⟨w, hw⟩
  have h1 := finrank_le_ker L' (LinearMap.ker Φ) fun x => LinearMap.ext fun y => by
    refine .trans ?_ (recip_mat a.isRep l hT (a.co_mem hc (hH x)) (a.val_mem y) fun v hv => ⟨_, fun g hg => a.co_inner (hM x ⟨v, hv⟩ g hg)⟩)
    rw [hΦ, ← Finset.sum_coe_sort (T.primes \ S.primes)]
    exact Finset.sum_congr rfl fun w _ => by rw [τ x w w.2]; rfl
  have h2 := finrank_ker_flip Φ
  have h3 := count_mat a.isRep (a.co ∘ₗ H ∘ₗ (LinearMap.ker L').subtype) (fun v => -a.e.toLinearMap ∘ₗ M v ∘ₗ (LinearMap.ker L').subtype)
    (fun x => lower_mat a.isRep hT (a.co_mem hc (hH x)) fun w hw => (τ x w hw).trans (by simp [L0 x w hw]))
    (fun x v g hg => a.co_inner (hM x v g hg)) fun x e e' => Subtype.ext <| inj x
      (funext fun g => by simpa [co_apply, mul_assoc] using congrArg (fun h => a.e.symm (h g) * X g) e) (by simpa using e') (L0 x)
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at h2
  rw [Fintype.card_fin] at h3
  change _ ≤ finrank k a.Z at h3
  omega

end Adj
end ArtinAllFields.Gal.Det
