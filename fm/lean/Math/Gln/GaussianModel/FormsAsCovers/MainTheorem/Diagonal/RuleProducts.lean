import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Defs
import Gln.GaussianModel.FormsAsCovers.NearClass.Diagonal.Jets

noncomputable section

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span)
open scoped ENNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {D D' E E' w : P → ℝ} {T T' : Set Site} {t t' : ℝ}

local notation "𝔽" => X.self.Fn

variable (X) in
theorem first_mono (l : t ≤ t') : t • X.first ≤ t' • X.first := smul_le_smul_of_nonneg_right l X.first_nonneg

variable (X) in
theorem convex_first (l : 0 ≤ t) : IsConvex (t • X.first) := Divisors.smul_mem l X.isConvex_first

theorem convex_zero : IsConvex (0 : P → ℝ) := Divisors.unit_mem (zero_mem _)

theorem lies_inv {F : Type} [OpField F] {σ : Fˣ} (h : Lies T σ.1) : Lies T σ⁻¹.1 :=
  h.of fun g e => (Units.inv_eq_of_mul_eq_one_right (by rw [← e, ← smul_mul', Units.mul_inv, smul_one])).symm

theorem commute_of_lies {F : Type} [OpField F] {a b : F} (h : Lies T a) (k : Lies Tᶜ b) : Commute a b := Apart.commute ⟨T, h, k⟩

theorem IsSlow.copy {η b} (γ : 𝔖) : IsSlow X η D b → IsSlow X η D (γ • b)
  | ⟨⟨c, l, τ, m, β, n, h⟩, σ, a, u, b⟩ => by
    obtain ⟨τ', m, e : X.self.fn τ' = γ • X.self.fn τ⟩ := Model.Over.smul_mem_sections_of_mem γ ⟨τ, m, rfl⟩
    obtain ⟨β', n, f : X.self.fn β' = γ • X.self.fn β⟩ := Model.Over.smul_mem_sections_of_mem γ ⟨β, n, rfl⟩
    exact ⟨⟨γ • c, by rwa [map_smul, ← smul_sub, rank_smul], τ', m, β', n, by rwa [e, f, map_smul, ← smul_mul', ← smul_sub, rank_smul, rank_smul]⟩,
      _, smul_mem_sections₃ γ a, u.map (MulDistribMulAction.toMonoidHom _ γ), smul_mul' γ σ _ ▸ smul_mem_sections₃ γ b⟩

namespace Pairing
variable (S : Pairing X) {N N' g : Set S.E} {f f' : S.E} {W W' : Submodule S.Φᵐᵒᵖ S.U}

def image (g : Set S.E) (W : Submodule S.Φᵐᵒᵖ S.U) : Submodule S.Φᵐᵒᵖ S.U := ⨆ f ∈ g, W.map (S.act f)

def ring : Subring S.E where
  carrier := {f | ∀ u ∈ S.all, f • u ∈ S.all}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {f g} h k u m := add_smul f g u ▸ add_mem (h u m) (k u m)
  mul_mem' {f g} h k u m := mul_smul f g u ▸ h _ (k u m)
  neg_mem' := by simp

variable {S}

theorem map_mul_act (f f' : S.E) (W : Submodule S.Φᵐᵒᵖ S.U) : W.map (S.act (f * f')) = (W.map (S.act f')).map (S.act f) := by ext; simp [mul_smul]

@[simp] theorem map_one_act (W : Submodule S.Φᵐᵒᵖ S.U) : W.map (S.act 1) = W := by ext; simp

theorem le_image (m : f ∈ g) : W.map (S.act f) ≤ S.image g W := le_iSup₂_of_le f m le_rfl

@[gcongr] theorem image_mono (l : g ⊆ N) (k : W ≤ W') : S.image g W ≤ S.image N W' := iSup₂_le fun _ m => (Submodule.map_mono k).trans (le_image (l m))

theorem image_sup : S.image g (W ⊔ W') = S.image g W ⊔ S.image g W' := by simp only [image, Submodule.map_sup, iSup_sup_eq]

@[simp] theorem image_one : S.image {1} W = W := by simp [image]

@[gcongr] theorem ideal_mono (l : N ⊆ N') : S.ideal N ≤ S.ideal N' := image_mono l le_rfl

theorem ideal_union : S.ideal (N ∪ N') = S.ideal N ⊔ S.ideal N' := iSup_union

theorem ideal_iUnion {ι : Sort*} (N : ι → Set S.E) : S.ideal (⋃ i, N i) = ⨆ i, S.ideal (N i) := iSup_iUnion ..

theorem map_image (c : ∀ a ∈ g, Commute f a) : (S.image g W).map (S.act f) = S.image g (W.map (S.act f)) := by
  simp only [image, Submodule.map_iSup, ← map_mul_act]; exact biSup_congr fun a m => by rw [(c a m).eq]

theorem map_ideal (m : f ∈ S.ring) (c : ∀ a ∈ N, Commute f a) : (S.ideal N).map (S.act f) ≤ S.ideal N :=
  (map_image c).trans_le (image_mono le_rfl (Submodule.map_le_iff_le_comap.2 m))

theorem injective_act (σ : S.Eˣ) : Function.Injective (S.act σ) := σ.isUnit.smul_bijective.1

theorem lat_mono (l : D ≤ D') : S.lat D ⊆ S.lat D' := Set.image2_subset_right (sections_mono₂ l)

theorem gen_mono (l : D ≤ D') : S.gen D ≤ S.gen D' := Rk.closure_mono (Submodule.span_mono (lat_mono l))

theorem lat_subset : S.lat D ⊆ S.gen D := Submodule.subset_span.trans (Rk.le_closure _)

theorem Rk_gen (D W) : Rk (S.gen D) W = Rk (span S.Φᵐᵒᵖ (S.lat D)) W := Rk.closure_left ..

theorem Rk_map_gen (h : ∀ u ∈ S.lat D, f • u ∈ W) : Rk ((S.gen D).map (S.act f)) W = 0 := by
  rw [Rk.map_left, Rk_gen]; exact Rk.eq_zero (Submodule.span_le.2 h)

theorem smul_mem_lat {s u} (m : s ∈ secs X D) : u ∈ S.lat D' → S.x s • u ∈ S.lat (D + D')
  | ⟨_, a, u, b, e⟩ => ⟨_, mul_mem_sections₂ m a, u, b, by simp only [← e, map_mul, mul_smul]⟩

theorem map_gen {s} (m : s ∈ secs X D) (D') : (S.gen D').map (S.act (S.x s)) ≤ S.gen (D + D') :=
  Rk.le_closure_iff.2 (Rk_map_gen fun _ h => Submodule.subset_span (smul_mem_lat m h))

theorem gen_le_all (c : IsConvex D) : S.gen D ≤ S.all := (le_iSup₂ (f := fun D (_ : IsConvex D) => S.gen D) D c).trans (Rk.le_closure _)

theorem Rk_all : Rk S.all W = 0 ↔ ∀ D, IsConvex D → Rk (S.gen D) W = 0 := by simp only [all, Rk.closure_left, Rk.iSup_eq_zero]

theorem mem_ring (c : IsConvex D) (h : ∀ E, ∀ u ∈ S.gen E, f • u ∈ S.gen (D + E)) : f ∈ S.ring :=
  (Rk.closed_closure _).comap (S.act f) (Rk_all.2 fun E e => Rk.eq_zero fun u m => gen_le_all (Divisors.add_mem c e) (h E u m))

theorem poly_mono (l : D ≤ E) (k : D' ≤ E') : S.poly D D' ≤ S.poly E E' := AddSubmonoid.closure_mono (Set.image2_subset (sections_mono₂ l) (sections_mono₂ k))

theorem smul_mem_closure (γ : 𝔖) (h : ∀ f ∈ N, γ • f ∈ N') (m : f ∈ AddSubmonoid.closure N) : γ • f ∈ AddSubmonoid.closure N' :=
  AddSubmonoid.closure_induction (fun f m => AddSubmonoid.subset_closure (h f m)) (by simp) (fun _ _ _ _ a b => smul_add γ (_ : S.E) _ ▸ add_mem a b) m

theorem copy_mem_poly (γ : 𝔖) : f ∈ S.poly D D' → γ • f ∈ S.poly D D' := smul_mem_closure γ <| Set.forall_mem_image2.2 fun _ a _ b =>
  ⟨_, smul_mem_sections₃ γ a, _, smul_mem_sections₃ γ b, by simp only [map_smul, smul_mul']⟩

namespace IsFree
variable (free : S.IsFree)
include free

theorem poly_gen (m : f ∈ S.poly D D') {u} (h : u ∈ S.gen E) : f • u ∈ S.gen (D + E) := by
  induction m using AddSubmonoid.closure_induction with
  | mem f m => obtain ⟨a, m, b, -, rfl⟩ := m; exact mul_smul (S.x a) _ u ▸ map_gen m E ⟨_, free.y_mem b E ⟨u, h, rfl⟩, rfl⟩
  | zero => simp
  | add f g _ _ a b => exact add_smul f g u ▸ add_mem a b

theorem terms_gen {k η} (m : f ∈ S.terms k η D D') {u} (h : u ∈ S.gen E) : f • u ∈ S.gen (D + E) := by
  obtain ⟨a, b, m, rfl⟩ := m
  simp only [Finset.sum_smul, mul_smul]; exact sum_mem fun l _ => map_gen (m l).1 E ⟨_, free.y_mem _ E ⟨u, h, rfl⟩, rfl⟩

theorem poly_mem (c : IsConvex D) (m : f ∈ S.poly D D') : f ∈ S.ring := mem_ring c fun _ _ => free.poly_gen m

theorem y_ring (s) : S.y s ∈ S.ring := mem_ring convex_zero fun E u m => (zero_add E).symm ▸ free.y_mem s E ⟨u, m, rfl⟩

omit free in
theorem _root_.FormsAsCovers.Summit.Diagonal.Pairing.x_ring {s} (c : IsConvex D) (m : s ∈ secs X D) : S.x s ∈ S.ring := mem_ring c fun E u h => map_gen m E ⟨u, h, rfl⟩

theorem den_mem (p : S.Rule) : p.den.1 ∈ S.ring := let ⟨_, c, m, _⟩ := p.deg; S.ring.mul_mem (x_ring c m) (free.y_ring _)

end IsFree

namespace Rule
variable {p q : S.Rule}

instance instOne : One S.Rule := ⟨1, 1, ∅, Set.finite_empty, 0, convex_zero, one_mem_secs_of_nonneg le_rfl, one_mem_secs_of_nonneg le_rfl, by simp⟩

instance instMul : Mul S.Rule := ⟨fun p q => ⟨p.σ * q.σ, p.τ * q.τ, p.B ∪ q.B, p.finite.union q.finite,
  let ⟨D, c, m, m', l⟩ := p.deg; let ⟨E, e, n, n', k⟩ := q.deg
  ⟨(D + E) ⊔ (D ⊔ E), Divisors.sup_mem (Divisors.add_mem c e) (Divisors.sup_mem c e), sections_mono₂ le_sup_left (mul_mem_sections₂ m n), sections_mono₂ le_sup_left (mul_mem_sections₂ m' n'),
    Set.union_subset (l.trans (poly_mono (by order) (by order))) (k.trans (poly_mono (by order) (by order)))⟩⟩⟩

def copy (γ : 𝔖) (p : S.Rule) : S.Rule := ⟨.map (MulDistribMulAction.toMonoidHom _ γ) p.σ, .map (MulDistribMulAction.toMonoidHom _ γ) p.τ, (γ • ·) '' p.B,
  p.finite.image _, p.deg.imp fun _ ⟨c, a, b, l⟩ => ⟨c, smul_mem_sections₃ γ a, smul_mem_sections₃ γ b, Set.image_subset_iff.2 fun _ m => copy_mem_poly γ (l m)⟩⟩

theorem val_den (p : S.Rule) : p.den.1 = S.x p.σ * S.y p.τ := rfl

theorem den_copy (γ : 𝔖) (p : S.Rule) : (p.copy γ).den.1 = γ • p.den.1 := by simp only [val_den, smul_mul', ← map_smul]; rfl

theorem GeneratesSectionsModulo.copy {b} (γ : 𝔖) (h : p.GeneratesSectionsModulo D w b) : (p.copy γ).GeneratesSectionsModulo D w ((γ • ·) '' b) := fun s m => by
  convert smul_mem_closure γ (Set.forall_mem_image2.2 fun f a c k => ?_) (h _ (smul_mem_sections₃ γ⁻¹ m)) using 1
  · simp only [den_copy, smul_mul', ← map_smul, smul_inv_smul]
  · exact ⟨γ • f, a.imp (Set.mem_image_of_mem _) (Set.mem_image_of_mem _), _, smul_mem_sections₃ γ k, by simp only [map_smul, smul_mul']⟩

def Slowly (p : S.Rule) (T : Set Site) (k : ℕ) (η : ℝ) (D w : P → ℝ) : Prop :=
  p.RuleLiesOnSites T ∧ ∃ (u : 𝔽) (b : Fin k → S.E), Lies T u ∧ (∀ j, b j ∈ S.terms k η w (D + w)) ∧ p.GeneratesSectionsModulo D w (.range (S.y u * b ·))

namespace RuleLiesOnSites

theorem mono (h : p.RuleLiesOnSites T) (l : T ⊆ T') : p.RuleLiesOnSites T' := ⟨⟨h.1.1.mono l, h.1.2.mono l⟩, fun f m => (h.2 f m).mono l⟩

theorem one : (1 : S.Rule).RuleLiesOnSites T := ⟨⟨.of_fixed smul_one, .of_fixed smul_one⟩, nofun⟩

theorem mul (h : p.RuleLiesOnSites T) (k : q.RuleLiesOnSites T) : (p * q).RuleLiesOnSites T := ⟨⟨(lying 𝔽 T).mul_mem h.1.1 k.1.1, (lying 𝔽 T).mul_mem h.1.2 k.1.2⟩, fun f m => m.elim (h.2 f) (k.2 f)⟩

theorem den (h : p.RuleLiesOnSites T) : Lies T p.den.1 := (lying S.E T).mul_mem (S.x.lies_iff.2 h.1.1) (S.y.lies_iff.2 h.1.2)

theorem rel (h : p.RuleLiesOnSites T) : ∀ f ∈ p.rel, Lies T f := Set.forall_mem_image.2 fun f m => (lying S.E T).mul_mem (lies_inv h.den) (h.2 f m)

end RuleLiesOnSites

theorem exists_on (p : S.Rule) : ∃ T : Set Site, T.Countable ∧ p.RuleLiesOnSites T :=
  have := p.finite.to_subtype
  (exists_lies ((p.σ.1, p.τ.1), fun f : p.B => f.1)).imp fun _ h => ⟨h.1, lies_prod.1 (lies_prod.1 h.2).1, fun f m => (lies_prod.1 h.2).2.apply ⟨f, m⟩⟩

theorem RuleLiesOnSites.copy (γ : 𝔖) (h : p.RuleLiesOnSites T) : (p.copy γ).RuleLiesOnSites (γ '' T) := ⟨⟨h.1.1.image γ, h.1.2.image γ⟩, Set.forall_mem_image.2 fun f m => (h.2 f m).image γ⟩

theorem RuleLiesOnSites.inter (h : p.RuleLiesOnSites T) (k : p.RuleLiesOnSites T') : p.RuleLiesOnSites (T ∩ T') := ⟨⟨h.1.1.inter k.1.1, h.1.2.inter k.1.2⟩, fun f m => (h.2 f m).inter (k.2 f m)⟩

theorem infinite_odd (c : T.Countable) : (Set.range odd \ T).Infinite := fun f =>
  Set.not_countable_univ (α := Site) (by simpa using ((f.countable.union c).preimage odd.injective).mono (s₁ := .univ) fun s _ => by simp [em'])

theorem exists_odd (p : S.Rule) (c : T.Countable) : ∃ γ, (p.copy γ).RuleLiesOnSites (.range odd \ T) :=
  let ⟨_, u, h⟩ := p.exists_on
  (Near.Diagonal.exists_into (S := .range odd \ T) Set.countable_empty u (Set.empty_subset _) (by simpa using infinite_odd c)).imp fun γ l => (h.copy γ).mono l.2

attribute [ext] Rule

instance instMonoid : Monoid S.Rule where
  mul_assoc _ _ _ := Rule.ext (mul_assoc ..) (mul_assoc ..) (Set.union_assoc ..)
  one_mul _ := Rule.ext (one_mul _) (one_mul _) (Set.empty_union _)
  mul_one _ := Rule.ext (mul_one _) (mul_one _) (Set.union_empty _)

theorem copy_mul {γ : 𝔖} (h : p.RuleLiesOnSites T) (fix : ∀ s ∈ T, γ s = s) : (q * p).copy γ = q.copy γ * p :=
  Rule.ext (Units.ext ((smul_mul' γ q.σ.1 p.σ).trans (congrArg _ (h.1.1.fixed fix)))) (Units.ext ((smul_mul' γ q.τ.1 p.τ).trans (congrArg _ (h.1.2.fixed fix))))
    ((Set.image_union ..).trans (congrArg _ (Set.EqOn.image_eq_self fun f m => (h.2 f m).fixed fix)))

theorem Rk_copy (free : S.IsFree) (γ : 𝔖) (p : S.Rule) (D) : Rk (S.gen D) (p.copy γ).ker = Rk (S.gen D) p.ker := by
  have : (p.copy γ).den⁻¹.1 = γ • p.den⁻¹.1 := Units.inv_eq_of_mul_eq_one_right <| by
    rw [den_copy, ← smul_mul', Units.mul_inv, smul_one]
  rw [← free.copy γ D p.rel, ker, rel, rel, this]; simp only [copy, Set.image_image, smul_mul']

@[simp] theorem ker_one : (1 : S.Rule).ker = ⊥ := by simp [ker, rel, ideal, show (1 : S.Rule).B = ∅ from rfl]

theorem map_ker (p : S.Rule) : p.ker.map (S.act p.den) = S.ideal p.B := by
  simp only [ker, rel, ideal, iSup_image, Submodule.map_iSup, ← map_mul_act, Units.mul_inv_cancel_left]

theorem mem_ker {u} : u ∈ p.ker ↔ p.den.1 • u ∈ S.ideal p.B := by
  rw [← p.map_ker]; exact ((injective_act p.den).mem_set_image (s := p.ker)).symm

theorem den_mul (h : q.RuleLiesOnSites T) (k : p.RuleLiesOnSites Tᶜ) : (q * p).den.1 = q.den * p.den := by
  change S.x (_ * _) * S.y (_ * _) = _
  rw [map_mul, map_mul]; exact (commute_of_lies (S.y.lies_iff.2 h.1.2) (S.x.lies_iff.2 k.1.1)).symm.mul_mul_mul_comm ..

theorem le_ker_mul (free : S.IsFree) (h : q.RuleLiesOnSites T) (k : p.RuleLiesOnSites Tᶜ) : p.ker ≤ (q * p).ker := fun _ m => by
  rw [mem_ker, den_mul h k, mul_smul]
  exact ideal_mono Set.subset_union_right (map_ideal (free.den_mem q) (fun f m => commute_of_lies h.den (k.2 f m)) ⟨_, mem_ker.1 m, rfl⟩)

theorem le_map_ker (free : S.IsFree) (h : q.RuleLiesOnSites T) (k : p.RuleLiesOnSites Tᶜ) : S.ideal q.B ⊔ p.ker ≤ (q * p).ker.map (S.act q.den) := by
  refine le_trans (b := (S.ideal (q * p).B).comap (S.act p.den)) (sup_le (fun u m => ?_) fun u m => ideal_mono Set.subset_union_right (mem_ker.1 m)) fun u m =>
    ⟨q.den⁻¹.1 • u, mem_ker.2 (by rwa [den_mul h k, (commute_of_lies h.den k.den).eq, smul_smul, Units.mul_inv_cancel_right]), by simp [smul_smul]⟩
  exact ideal_mono Set.subset_union_left (map_ideal (free.den_mem p) (fun f m => (commute_of_lies (h.2 f m) k.den).symm) ⟨u, m, rfl⟩)

theorem Rk_mul_le (free : S.IsFree) (h : q.RuleLiesOnSites T) (k : p.RuleLiesOnSites Tᶜ) (W : Submodule S.Φᵐᵒᵖ S.U) : Rk W (q * p).ker ≤ Rk (W.map (S.act q.den)) (S.ideal q.B ⊔ p.ker) :=
  (Rk.map_eq (injective_act q.den) ..).ge.trans (Rk.anti_right (le_map_ker free h k))

end Rule

theorem Contacts.TransfersDegree.exists_odd {C : S.Contacts} {ε} (h : C.TransfersDegree D w) (pos : 0 < ε) :
    ∃ k, ∀ η > 0, ∀ ⦃T : Set Site⦄, T.Countable → ∃ p : S.Rule, p.Slowly (.range odd \ T) k η D w ∧ C.Slight ε p.B := by
  refine (h ε pos).imp fun k h η z T c => ?_
  obtain ⟨p, ⟨u, _⟩, b, -, m, t, s, -⟩ := h η z
  obtain ⟨⟨U, cU, o⟩, V, cV, l⟩ := And.intro p.exists_on (exists_lies u)
  obtain ⟨γ, -, sub⟩ := Near.Diagonal.exists_into (S := .range odd \ T) Set.countable_empty (cU.union cV) (Set.empty_subset _) (by simpa using Rule.infinite_odd c)
  refine ⟨p.copy γ, ⟨((o.mono (by simp)).copy γ).mono sub, γ • u, (γ • b ·), ((l.mono (by simp)).image γ).mono sub, fun j => ?_, ?_⟩, C.copy γ s⟩
  · obtain ⟨x, y, m, e⟩ := m j
    exact ⟨_, _, fun l => ⟨smul_mem_sections₃ γ (m l).1, (m l).2.copy γ⟩, by simp only [← e, Finset.smul_sum, smul_mul', map_smul]⟩
  · simpa only [← Set.range_comp', smul_mul', map_smul] using t.copy γ

end Pairing

end FormsAsCovers.Summit.Diagonal
