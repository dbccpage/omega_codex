import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.FittingIdeals.FilteredLimit
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.SelmerLift.EdgeCocycle
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.FittingIdeals.QuotientDefs
noncomputable section
namespace ArtinSoluble.L.Rep.SelmerComparison
open ArtinSoluble.R R.Setting R.Bounds LinearMap TensorProduct Function
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {n : ℕ} {A ℭ B C E E' E'' : Type} [CommRing A] [CommRing ℭ] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra ℭ B] [Algebra B C] [AddCommGroup E] [Module B E] [AddCommGroup E'] [Module B E']

section
variable {G ν a b : Type} [Fintype b] {F : Families A B G ν} {Δ : Matrix a b B} {u} (P : Presents F Δ u)
  [Module A E] [IsScalarTower A B E] {h : G → ν → E}
include P
theorem pres_map [Module A E'] [IsScalarTower A B E'] (hh : h ∈ F E) (φ : E →ₗ[B] E') : (fun g i => φ (h g i)) ∈ F E' := by
  obtain ⟨x, hx : _ = _, rfl⟩ := (P E).surjOn hh
  simp only [map_matVec]
  exact (P E').mapsTo (funext fun i => by rw [← map_matVec, hx]; exact map_zero _)

theorem pres_pi {M : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module B (M n)] [∀ n, Module A (M n)] [∀ n, IsScalarTower A B (M n)]
    {h : ∀ n, G → ν → M n} (hh : ∀ n, h n ∈ F (M n)) : (fun g i n => h n g i) ∈ F (∀ n, M n) := by
  choose x hx e using fun n => (P _).surjOn (hh n)
  refine Set.mem_of_eq_of_mem ?_ <| (P (∀ n, M n)).mapsTo (x := fun i n => x n i) (funext₂ fun i n => by simpa [mvec] using congrFun (hx n) i)
  ext g i n; simp [← e, mvec]

theorem pres_kill (hh : h ∈ F E) (π : E →ₗ[B] E') (z : ∀ g i, π (h g i) = 0) : ∃ s : Finset E,
    ∀ (M : Type) [AddCommGroup M] [Module B M] (ψ : E →ₗ[B] M), (∀ r ∈ s, π r = 0 → ψ r = 0) → ∀ g i, ψ (h g i) = 0 := by
  classical
  let := Module.compHom E' (algebraMap A B)
  have : IsScalarTower A B E' := .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨x, hx : _ = _, rfl⟩ := (P E).surjOn hh
  have := (P E').injOn (x₁ := fun j => π (x j)) (funext fun i => by rw [← map_matVec, hx]; exact map_zero _) (x₂ := 0)
    (funext fun _ => by simp [mvec]) (funext₂ fun g i => by simpa [mvec] using z g i)
  exact ⟨Finset.univ.image x, fun M _ _ ψ k g i => by simp [mvec, fun j => k (x j) (by simp) (congrFun this j)]⟩
end

variable [Module ℭ E] [IsScalarTower ℭ B E] [Module ℭ E'] [IsScalarTower ℭ B E']

theorem co_co [AddCommGroup E''] [Module B E''] [Module ℭ E''] [IsScalarTower ℭ B E''] {P : Type} [AddCommGroup P] [Module ℭ P]
    (ψ : E' →ₗ[B] E'') (φ : E →ₗ[B] E') (x : P ⊗[ℭ] E) : co ψ (co φ x) = co (ψ ∘ₗ φ) x := (lTensor_comp_apply _ _ _ x).symm

variable {X Y : Cplx ℭ D.GK (D.Adm n)} {loc : X.Hom Y} {𝔫 : Ideal ℭ} {V : MatRep D.GK (ZMod p) ℭ} {η : D.GK →* Bˣ} {L : D.Adm n}

theorem IsTw.map {x : X.C1.obj L ⊗[ℭ] E} {y} (h : IsTw η X x y) (φ : E →ₗ[B] E') : IsTw η X (co φ x) fun g => co φ (y g) :=
  ⟨by rw [rl, h.cyc, map_zero], fun g => by rw [rl, h.d, map_sub, twistedTensorAction_co], fun g k => by rw [h.mul, map_add, twistedTensorAction_co]⟩

theorem VanishesInLocalization.map {x : X.C1.obj L ⊗[ℭ] E} {y} (h : VanishesInLocalization η loc x y) (φ : E →ₗ[B] E') : VanishesInLocalization η loc (co φ x) fun g => co φ (y g) :=
  let ⟨b, b1, b2⟩ := h; ⟨co φ b, by rw [rl, rl, b1], fun g => by rw [rl, b2, map_sub, twistedTensorAction_co]⟩

structure Fine (M : R.Sys ℭ D.GK (D.Adm n)) : Prop where
  flat : ∀ L, Module.Flat ℭ (M.obj L)
  fix : ∀ L : D.Adm n, ∀ g ∈ L.L.sub, ∀ x, M.ρ L g x = x

variable (loc 𝔫 V) in
structure Input where
  (x0 : Fine X.C0) (x1 : Fine X.C1) (x2 : Fine X.C2) (y0 : Fine Y.C0) (y1 : Fine Y.C1)
  unr : ∀ g ∈ inertiaOff D.K.toSubgroup D.pR, V g = 1
  T : Dir (D.Adm n)
  all : ∀ L, L ∈ T.set
  rep : X.Represents T 𝔫 V
  acyclic : ∀ (E : Type) [AddCommGroup E] [Module ℭ E], R.Lift.Nil 𝔫 E → (X.tensor E).Acyclic T
  forbid : ∀ w ∉ D.pR, ∀ L : D.Adm n, w.Unram D.K L.L.U → ∃ T : Dir (D.Adm n), L ∈ T.set ∧
    (∀ N ∈ T.set, w.Unram D.K N.L.U) ∧ ∀ (E : Type) [AddCommGroup E] [Module ℭ E], R.Lift.Nil 𝔫 E → (X.tensor E).Acyclic T
  retr : ∀ m, Local.Retractions (pPlaces p) 𝔫 (𝔫 ^ (m + 1)) (R.Main.act X T) (R.Main.act Y T) (loc.fn T)
  desc : ∀ L, ∃ N, L ≤ N ∧ ∀ (E : Type) [AddCommGroup E] [Module ℭ E], R.Lift.Nil 𝔫 E → Desc (X.tensor E) T N.L.sub N
  prodInj : ∀ L, ProdInj X L

def out (a : L.L.Gal) : D.GK := Quotient.out a
@[simp] theorem toGal_out (a : L.L.Gal) : L.L.toGal (out a) = a := Quotient.out_eq a

variable (I : Input loc 𝔫 V) (hη : ∀ g ∈ L.L.sub, η g = 1) {S : Set (Place p)}

include hη in
theorem Fine.twistedTensorAction_congr {M : R.Sys ℭ D.GK (D.Adm n)} (h : Fine M) {g g'} (e : L.L.toGal g = L.L.toGal g') (x : M.obj L ⊗[ℭ] E) :
    twistedTensorAction η M g x = twistedTensorAction η M g' x := by
  have : η g = η g' := by simpa [inv_mul_eq_one] using hη _ (QuotientGroup.eq.1 e)
  simp only [twistedTensorAction, sc, this, ρ_congr (h.fix L) e]

local notation "𝐖" => MatRep.twist (MatRep.base V B) η

include hη in
theorem Input.exists_edge [Module A E] [IsScalarTower A B E] (hS : D.pR ⊆ S) (hL : UnramOutside D.K L.L.U S) (k : R.Lift.Nil 𝔫 E)
    {x : X.C1.obj L ⊗[ℭ] E} {y} (t : IsTw η X x y) (hy : ∀ g ∈ L.L.sub, y g = 0) : ∃ h ∈ (𝐖).Z1 A S E, IsEdge I.rep k η x y h := by
  obtain ⟨h, e, m⟩ := t.exists_edge I.rep k I.all (I.acyclic E k)
  refine ⟨h, ⟨m, .of_isLocallyConstant ((IsLocallyConstant.iff_exists_open _).2 fun g => ?_), ?_⟩, e⟩
  · obtain ⟨N, z⟩ := e.exists_layer I.all hη hy I.x0.fix
    exact ⟨{g' | g⁻¹ * g' ∈ N.sub}, N.U.isOpen.preimage (continuous_subtype_val.comp (continuous_const.mul continuous_id)),
      by simp, fun g' hg => by rw [← mul_inv_cancel_left g g', m, z _ hg, map_zero, add_zero]⟩
  · rintro g ⟨w, hw, hg⟩
    obtain ⟨T, h1, h2, h3⟩ := I.forbid w (mt (@hS w) hw) L (hL w hw)
    exact e.eq_zero I.all hη hy I.x0.fix (h3 E k) h1 t.cyc (fun N hN => h2 N hN ⟨hg, g.2⟩) (I.unr g ⟨w, mt (@hS w) hw, hg⟩)

variable {f : (ℕ → B) →ₐ[B] C} [Module C E] [IsScalarTower B C E]

local notation "TOW" => Tow A ℭ (fun n => Ideal.map (algebraMap ℭ B) (𝔫 ^ n)) f

omit [Module ℭ E] [IsScalarTower ℭ B E] [IsScalarTower B C E] in
theorem Tow.kills' (t : TOW E) (n) : R.Lift.Kills (𝔫 ^ n) (t.M n) := fun a ha x =>
  (algebraMap_smul B a x).symm.trans (t.kills n _ (Ideal.mem_map_of_mem _ ha) x)

variable (η S) in
structure Linked (t : TOW E) (x : X.C1.obj L ⊗[ℭ] ∀ n, t.M n) (y : D.GK → X.C0.obj L ⊗[ℭ] ∀ n, t.M n)
    (h : D.GK → ZMod p → ∀ n, t.M n) : Prop where
  tw : IsTw η X x y
  zero : ∀ g ∈ L.L.sub, y g = 0
  mem : h ∈ ((V.base B).twist η).Z1 A S _
  edge : ∀ n, IsEdge I.rep ⟨n, t.kills' n⟩ η (co (proj (R := B) n) x) (fun g => co (proj (R := B) n) (y g)) fun g i => h g i n

variable {I} {a b : ℕ} {Δ : Matrix (Fin a) (Fin b) B} {u} (P : Presents (((V.base B).twist η).Z1 A S) Δ u)
  (hf : ∀ a, (∀ n, a n ∈ (𝔫 ^ n).map (algebraMap ℭ B)) → f a = 0)
include P

theorem Linked.map {t t' : TOW E} {x : X.C1.obj L ⊗[ℭ] _} {y h} (l : Linked η I S t x y h) (φ : ∀ n, t.M n →ₗ[B] t'.M n) :
    Linked η I S t' (co (piMap φ) x) (fun g => co (piMap φ) (y g)) fun g i => piMap φ (h g i) :=
  ⟨l.tw.map _, fun g hg => by rw [l.zero g hg, map_zero], pres_map P l.mem _, fun n => by
    have := (l.edge n).map ⟨n, t'.kills' n⟩ (I.all L) (φ n)
    simp only [co_co] at this ⊢; exact this⟩

include hη hf

theorem exists_linked (hS : D.pR ⊆ S) (hL : UnramOutside D.K L.L.U S) (inj : Injective ((X.d0.app L).rTensor E))
    {x₀ : X.C1.obj L ⊗[ℭ] E} (hx : (X.d1.app L).rTensor E x₀ = 0) (inv : ∀ g, IsCob X L (twistedTensorAction η X.C1 g x₀ - x₀)) :
    ∃ (t : TOW E) (x y h : _), Linked η I S t x y h ∧ co t.π x = x₀ := by
  have f0 := I.x0.flat; have f1 := I.x1.flat; have f2 := I.x2.flat
  choose y₀ hy using fun a : L.L.Gal => inv (out a)
  obtain ⟨s, s1, s2⟩ := ((eventually_lift x₀).and (Filter.eventually_all.2 fun a => eventually_lift (y₀ a))).exists
  obtain ⟨t, -, -, hs⟩ := (default : TOW E).adjoin hf s
  obtain ⟨x, rfl⟩ := s1 _ (t.π.restrictScalars ℭ) hs
  choose y ey using fun a => s2 a _ (t.π.restrictScalars ℭ) hs
  have e1 := eventually_eq (t.π.restrictScalars ℭ) ((X.d1.app L).rTensor _ x) 0 (by rw [← rl, hx, map_zero])
  have e2 a := eventually_eq (t.π.restrictScalars ℭ) ((X.d0.app L).rTensor _ (y a)) (twistedTensorAction η X.C1 (out a) x - x)
    (by rw [← rl, ey, hy, map_sub, twistedTensorAction_co])
  have e3 (a : L.L.Gal × L.L.Gal) := eventually_eq (t.π.restrictScalars ℭ) (y (a.1 * a.2)) (y a.1 + twistedTensorAction η X.C0 (out a.1) (y a.2))
    (inj (by
      rw [map_add, ← twistedTensorAction_co, ey, ey, ey, map_add, app_twistedTensorAction, hy, hy, hy, map_sub, ← twistedTensorAction_mul,
        I.x1.twistedTensorAction_congr hη (g' := out a.1 * out a.2) (by simp)]; abel))
  obtain ⟨s, k1, k2, k3⟩ := (e1.and ((Filter.eventually_all.2 e2).and (Filter.eventually_all.2 e3))).exists
  obtain ⟨t', φ, hφ, hs⟩ := t.kill s
  have tw : IsTw η X (co (piMap φ) x) fun g => co (piMap φ) (y (L.L.toGal g)) :=
    ⟨by rw [rl, k1 _ ((piMap φ).restrictScalars ℭ) hs, map_zero],
      fun g => by rw [rl, k2 _ _ ((piMap φ).restrictScalars ℭ) hs, map_sub, twistedTensorAction_co, I.x1.twistedTensorAction_congr hη (toGal_out _)],
      fun g k => by rw [map_mul, k3 (_, _) _ ((piMap φ).restrictScalars ℭ) hs, map_add, twistedTensorAction_co, I.x0.twistedTensorAction_congr hη (toGal_out _)]⟩
  have z g (hg : g ∈ L.L.sub) : co (piMap φ) (y (L.L.toGal g)) = 0 := by
    have o (w : X.C0.obj L ⊗[ℭ] ∀ n, t'.M n) : twistedTensorAction η X.C0 1 w = w :=
      CompatibilityTheory.TensorProduct.induction_on w (map_zero _) (by (try (simp))) fun _ _ a b => by erw [map_add, a, b]
    rw [L.L.toGal_eq_one.2 hg]
    simpa only [mul_one, map_one, o, left_eq_add] using tw.mul 1 1
  choose h hh e using fun n => I.exists_edge (A := A) hη hS hL ⟨n, t'.kills' n⟩ (tw.map (proj n)) fun g hg => by rw [z g hg, map_zero]
  exact ⟨t', _, _, _, ⟨tw, z, pres_pi P hh, e⟩, by rw [co_co, hφ]⟩

theorem Linked.isCob {t : TOW E} {x : X.C1.obj L ⊗[ℭ] _} {y h} (l : Linked η I S t x y h) (hW : (𝐖).IsRep A S)
    (c : (fun g i => t.π (h g i)) ∈ range (cobd ((𝐖).tensor E))) : ∃ (N : _) (k : L ≤ N), IsCob X N ((X.C1.res k).rTensor E (co t.π x)) := by
  classical
  obtain ⟨N, k, d⟩ := I.desc L
  obtain ⟨v, hv⟩ := c
  obtain ⟨t₁, φ, hφ, hs⟩ := t.adjoin hf (Finset.univ.image v)
  choose w hw using fun i => hs (v i) (by simp)
  have l₁ := l.map P φ
  have m : cobd ((𝐖).tensor _) w ∈ (𝐖).Z1 A S (∀ n, t₁.M n) := IsContCocycle.cobd (hW.cont.orbit w) fun g hg => by
    rw [MatRep.tensor_apply, hW.unr g hg, matVec_one]
  obtain ⟨s, hs⟩ := pres_kill P (sub_mem m l₁.mem) t₁.π fun g i => by
    have := congrFun₂ hv g i
    rw [← hφ, ← funext hw] at this
    simp only [Pi.sub_apply, map_sub, sub_eq_zero, cobd_apply, MatRep.tensor_apply, map_matVec]; exact this
  obtain ⟨t₂, ψ, hψ, ks⟩ := t₁.kill s
  have l₂ := l₁.map P ψ
  obtain ⟨z, hz⟩ := I.prodInj N t₂.M ((X.C1.res k).rTensor _ (co (piMap ψ) (co (piMap φ) x)))
    (((X.d1.tensor _).app_res k _).trans ((congrArg _ l₂.tw.cyc).trans (map_zero _))) fun n => by
      rw [← rl]
      refine (l₂.edge n).isCob I.all hη (fun g hg => by rw [l₂.zero g hg, map_zero]) k (d _ ⟨n, t₂.kills' n⟩) (l₂.tw.map _).cyc
        ⟨fun i => ψ n (w i n), funext₂ fun g i => ?_⟩
      simpa [sub_eq_zero, mvec] using congrFun (hs _ _ ks g i) n
  exact ⟨N, k, co t₂.π z, by rw [rl, hz, ← rl, co_co t₂.π, hψ, co_co, hφ]⟩

theorem Linked.trivialOn {t : TOW E} {x : X.C1.obj L ⊗[ℭ] _} {y h} (l : Linked η I S t x y h)
    (inj : Injective ((Y.d0.app L).rTensor E)) (c : IsCob Y L ((loc.f1.app L).rTensor E (co t.π x))) :
    (fun g i => t.π (h g i)) ∈ ArtinSoluble.trivialOn ((𝐖).tensor E) (pPlaces p) := fun v hv => by
  have f0 := I.y0.flat; have f1 := I.y1.flat
  obtain ⟨b, hb⟩ := c
  obtain ⟨s, s1⟩ := (eventually_lift b).exists
  obtain ⟨t₁, φ, hφ, hs⟩ := t.adjoin hf s
  obtain ⟨b, rfl⟩ := s1 _ (t₁.π.restrictScalars ℭ) hs
  have l₁ := l.map P φ
  rw [← hφ, ← co_co] at hb
  generalize co (piMap φ) x = x, (fun g => co (piMap φ) (y g)) = y at l₁ hb
  have e1 := eventually_eq (t₁.π.restrictScalars ℭ) ((Y.d0.app L).rTensor _ b) ((loc.f1.app L).rTensor _ x) (by rw [← rl, hb, rl])
  have e2 (a : L.L.Gal) := eventually_eq (t₁.π.restrictScalars ℭ) ((loc.f0.app L).rTensor _ (y (out a))) (twistedTensorAction η Y.C0 (out a) b - b)
    (inj (by
      rw [map_sub, map_sub, ← twistedTensorAction_co, app_twistedTensorAction, hb, ← app_twistedTensorAction, ← map_sub, ← (l₁.tw.map t₁.π).d, ← rl]
      exact (loc.tensor E).comm0 _))
  obtain ⟨s, k1, k2⟩ := (e1.and (Filter.eventually_all.2 e2)).exists
  obtain ⟨t₂, ψ, hψ, ks⟩ := t₁.kill s
  have d : VanishesInLocalization η loc (co (piMap ψ) x) fun g => co (piMap ψ) (y g) :=
    ⟨co (piMap ψ) b, by rw [rl, rl, k1 _ ((piMap ψ).restrictScalars ℭ) ks], fun g => by
      have := l₁.tw.mul g (g⁻¹ * out (L := L) (L.L.toGal g))
      rw [mul_inv_cancel_left, l₁.zero _ (QuotientGroup.eq.1 (toGal_out (L := L) (L.L.toGal g)).symm), map_zero, add_zero] at this
      rw [rl, ← this, k2 _ _ ((piMap ψ).restrictScalars ℭ) ks, map_sub, twistedTensorAction_co, I.y0.twistedTensorAction_congr hη (toGal_out _)]⟩
  choose w hw using fun n => ((l₁.map P ψ).edge n).trivialOn I.all (I.retr n)
    ((t₂.kills' n).anti (Ideal.pow_le_pow_right n.le_succ)) (d.map _) v hv
  refine ⟨fun i => t₂.π fun n => w n i, fun g hg => funext fun i => ?_⟩
  rw [← hφ, ← hψ, Pi.sub_apply, MatRep.tensor_apply, ← map_matVec, ← map_sub]
  exact congrArg t₂.π (funext fun n => by simpa [mvec] using congrFun (hw n g hg) i)

end ArtinSoluble.L.Rep.SelmerComparison
