import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestOperator
import Gln.ArtinConjecture.AllFields.EveryField.Operators.BoundedChains.Defs
noncomputable section
open scoped Classical Pointwise
open Matrix Module Topology Function
namespace ArtinAllFields.EF.Op.TestVectors₂.Cut
open Ch ArtinAllFields.Cx Lc
open scoped ArtinAllFields.Cx.Tr
variable {p N g n : ℕ} [Fact p.Prime] {K R 𝒟 𝒟' V W M α : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup 𝒟] [AddCommGroup 𝒟'] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup M] {X : Side p K} {S 𝔲 : Set (Pl K)} {U : Subgroup (GA K N)}
  {ρ : Representation ℤ (GeneralLinearOver K N × GeneralLinearOver K N) 𝒟} {ρ' : Representation ℤ (GeneralLinearOver K N × GeneralLinearOver K N) 𝒟'} {𝒮₂ : Submodule R (GA K N → V)} {𝒮₁ 𝒮 : Submodule R (GA K N → W)}
  {A : Set (Pos K)} {c : Ker N N K 𝒟} {c' : Ker N N K 𝒟'} {t : Test N K 𝒟 V W} {f : GA K N → V} {s : List (SubspaceFlagVertex K N)} {u : GA K N} {y : Mat K N N}

section
variable (X S 𝔲 n ρ c t 𝒮₂ s f)

def Fix (H : Mat K N N → α) : Prop := ∀ u ∈ cong n K N, part (wild p K \ 𝔲) u = u → ∀ y, H ((X.nat u).val * y) = H y

structure IsCoc : Prop extends IsKer S 𝔲 c ρ where
  closed : ∀ r Y, Kron.IsTest (invOn N S) Y → Fix n X 𝔲 (· ∈ Y) → cob (c · Y) r = 0

def IsLoc : Prop := ∀ u ∈ cong n K N, part (wild p K \ 𝔲) u = u → ∀ f ∈ 𝒮₂, (∀ a, f (u * a) = f a) → ∀ x a, t (x / X.cls u) f (u * a) = t x f a

def Gen : Prop := ∀ u ∈ cong n K N, part (wild p K) u = u → (∀ a, f (u * a) = f a) ∧ ∀ j ∈ s, (X.emb j.g)⁻¹ * u * X.emb j.g ∈ cong p K N
end

@[elab_as_elim] theorem bdd_ind {Ψ : OrdinaryCoefficientSystem N K R V} {P : Ψ.Ch → Prop} {x} (m : x ∈ BoundedChains.Bdd X n Ψ) (of : ∀ s, ∀ f ∈ Ψ.sub s, Gen n X f s → P (Ψ.of s f))
    (add : ∀ x y, P x → P y → P (x + y)) : P x := by
  induction m using Submodule.closure_induction with
  | zero => simpa using of [] 0 (zero_mem _) (by simp [Gen])
  | add x y _ _ a b => exact add x y a b
  | smul_mem r x m =>
    obtain ⟨s, f, m, rfl, k⟩ := m
    rw [← (Ψ.isCo_of.lin s).smul r f m]
    exact of s _ (Submodule.smul_mem _ r m) fun u a b => (k u a b).imp_left fun e _ => congrArg (r • ·) (e _)

theorem exists_cut (hc : TestVectors₂.IsCoc S 𝔲 c ρ) (ι : 𝒟' →+ 𝒟) (pr : 𝒟 →+ 𝒟') (inv : LeftInverse pr ι) (eqv : ∀ γ D, ι (ρ' γ D) = ρ γ (ι D))
    (bd : ∀ r Y, Kron.IsTest (invOn N S) Y → Fix n X 𝔲 (· ∈ Y) → c r Y ∈ Set.range ι) :
    ∃ c', IsCoc n X S 𝔲 ρ' c' ∧ ∀ r Y, Kron.IsTest (invOn N S) Y → Fix n X 𝔲 (· ∈ Y) → ι (c' r Y) = c r Y := by
  let P (γ) : 𝒟 →+ 𝒟' := (ρ' γ).toAddMonoidHom.comp (pr.comp (ρ γ⁻¹).toAddMonoidHom)
  have e (γ r Y) (t : Kron.IsTest (invOn N S) Y) (k : Fix n X 𝔲 (· ∈ Y)) : ι (P γ (c r Y)) = c r Y := by
    obtain ⟨D, e⟩ := bd r Y t k
    simp [P, ← e, ← eqv, inv _]
  refine ⟨fun r Y => P (r.map (·.g)).headI (c r Y), ⟨⟨fun r => (hc.dist r).map (P _), fun r F Y a b t => ?_, fun γ r Y t => ?_⟩, fun r Y t k => inv.injective ?_⟩, fun r => e _ r⟩
  · rw [hc.supp r F Y a b t, map_zero]
  · rw [hc.sym γ r Y t]
    rcases r with _ | ⟨v, r⟩
    · have : c [] Y = 0 := by simpa [ArtinSoluble.Z.K.cob_cons] using hc.closed [default] Y t
      simp [this]
    · simp [P, Tr.movePairVertex]
  · rw [ArtinSoluble.Z.K.map_cob, map_zero]
    simpa only [fun γ r => e γ r Y t k] using hc.closed r Y t

theorem vectorValuedIntegral_congr {H : Mat K N N → 𝒟 →+ W} {μ μ' : _ → 𝒟} (h : IsSch (invOn N S) H) (k : Fix n X 𝔲 H)
    (e : ∀ Y, Kron.IsTest (invOn N S) Y → Fix n X 𝔲 (· ∈ Y) → μ Y = μ' Y) : vectorValuedIntegral₂ μ H = vectorValuedIntegral₂ μ' H := finsum_congr fun w => by
  obtain rfl | z := eq_or_ne w 0
  · rfl
  · rw [e _ (h.fibre z) fun u a b y => by simp only [Set.mem_preimage, k u a b]]

theorem part_of {T T' : Set (Pl K)} (e : part T u = u) (le : T ⊆ T') : part T' u = u := by rw [← e, part_part, Set.inter_eq_right.2 le]

theorem part_one {T T' : Set (Pl K)} (e : part T u = u) (le : T ⊆ T'ᶜ) : part T' u = 1 := by simpa [part_of e le] using part_mul_compl T' u

theorem nat_mul (lev : IsLev p S) (e : part (wild p K \ 𝔲) u = u) (m : y ∈ invOn N S) :
    X.nat (gOf (S \ 𝔲) ((X.nat u).val * y)) = u * X.nat (gOf (S \ 𝔲) y) ∧ gOf (S ∩ 𝔲) ((X.nat u).val * y) = gOf (S ∩ 𝔲) y := by
  obtain ⟨g, r⟩ := exists_rel lev.finite m
  have r' : Tr.Rel S ((X.nat u).val * y) (X.nat u * g) := by rw [Tr.Rel, ← Matrix.mul_smul, r, Matrix.mul_smul]; rfl
  simp only [gOf_eq r Set.diff_subset, gOf_eq r' Set.diff_subset, gOf_eq r Set.inter_subset_left, gOf_eq r' Set.inter_subset_left, map_mul, ← X.nat_part]
  rw [part_of e (Set.diff_subset_diff_left lev.wild), part_one (T' := S ∩ 𝔲) e fun _ a b => a.2 b.2, X.nat_nat]; simp

theorem fix_piece (h : IsLvl X S 𝔲 U) (lc : IsLoc n X 𝔲 𝒮₂ t) (m : f ∈ 𝒮₂) (k : Gen n X f s) (ν : Mat K N N → ℤ)
    (hν : ∀ y y', (∀ j ∈ s, ∀ a, lat X (S \ 𝔲) U j (a, y) = lat X (S \ 𝔲) U j (a, y')) → ν y = ν y') (a) :
    Fix n X 𝔲 fun y => ν y • corr X S 𝔲 (t · f) (a, y) := by
  intro u hu e y
  have i : (X.nat u).val * y ∈ invOn N S ↔ y ∈ invOn N S := forall₂_congr fun v _ => by
    rw [det_mul, map_mul, mul_ne_zero_iff, and_iff_right ((isUnits_det_units _).map (ev v)).ne_zero]
  obtain z | my := em' (y ∈ invOn N S)
  · simp only [corr_eq_zero_of_not_mem_invOn X (z := (a, _)) z, corr_eq_zero_of_not_mem_invOn X (z := (a, _)) (i.not.2 z), smul_zero]
  obtain ⟨e₁, e₂⟩ := nat_mul (X := X) h.lev e my
  rw [Set.inter_eq_right.2 h.le] at e₂
  obtain ⟨kf, ks⟩ := k u hu (part_of e Set.diff_subset)
  have le : wild p K \ 𝔲 ⊆ S := Set.diff_subset.trans h.lev.wild
  refine congrArg₂ (· • ·) (hν _ _ fun j mj a => ?_) ?_
  · simp only [lat, e₁]
    rw [leftCoset_eq_iff]
    generalize X.nat (gOf (S \ 𝔲) y) = g
    convert (h.part_mem (T := S \ 𝔲) fun _ a => a.2).2 (part_mem_cong _ (ks j mj)) using 1
    generalize X.emb j.g = b, S \ 𝔲 = T
    exact ga_ext fun v => by by_cases q : v ∈ T <;> simp [q, mul_assoc]
  simp only [corr, i, e₁, e₂, term_eq]
  refine if_congr .rfl (finsum_congr fun q => congrArg₂ (· • ·) ?_ ?_) rfl
  · have := st_conj (S := S) (b := q.out) (y := y) (a := a) 1 (X.nat u)
    rw [Units.val_one, Matrix.mul_one, one_mul] at this
    exact this.trans (st_congr (by rw [map_mul, map_inv, ← X.nat_part, part_one e (by rwa [compl_compl])]; simp) rfl)
  · have (b : GA K N) : mix S (u * b, q.out) = u * mix S (b, q.out) := e ▸ mix_left le
    rw [mul_assoc, this, map_mul X.cls, mul_comm (X.cls u), ← div_div, lc u hu e f m kf]

theorem fix_coef (h : IsLvl X S 𝔲 U) (lc : IsLoc n X 𝔲 𝒮₂ t) (m : f ∈ 𝒮₂) (k : Gen n X f s) {l} (le : l ⊆ s) (F : _ → List (FibreVertex₂ K N) → ℤ) (b a) :
    Fix n X 𝔲 fun y => Ch.Pl.coef F (lat X (S \ 𝔲) U) (corr X S 𝔲 (t · f)) l b (a, y) :=
  fix_piece h lc m k _ (fun _ _ e => congrArg (F · b) (List.map_congr_left fun j m => e j (le m) a)) a

theorem pull_mem {G I J 𝒜 Y : Type} {𝔉 : Fib G I} {D F} {ℓ : J → Y → 𝒜} {η : _ → (Y → W) → M} {s x} {Z : AddSubgroup M}
    (h : ∀ l ⊆ s, ∀ b r, η r (Ch.Pl.coef F ℓ x l b) ∈ Z) : 𝔉.pull D F ℓ η s x ∈ Z :=
  sum_mem fun _ _ => zsmul_mem (finsum_induction (· ∈ Z) Z.zero_mem (fun _ _ => Z.add_mem) fun b => Shuffle.ez_mem_of_forall_mem fun r => by intros; exact h _ (List.take_subset _ _) _ r) _

theorem map_pull_op {G Γ I J 𝒜 Y Q : Type} [Group G] [Group Γ] [Fintype Q] [Module R M] {𝔉 : Fib G I} {α : G →* Equiv.Perm 𝒜} {D F good} {Ψ : Sys R Γ J V}
    {Φ Φ' : Sys R (G × Γ) (I × J) (Y → W)} {mv k ℓ ℓ'} {w : Q → _} {e O} (h : EndomorphismConvolution.Data 𝔉 α good Ψ Φ Φ' mv k ℓ ℓ' w e O) (hf : 𝔉.IsFam D α good F) (C : Φ'.Ch →ₗ[R] M)
    {η : _ → _ → M} (hC : ∀ r, ∀ x ∈ Φ'.sub r, C (Φ'.of r x) = η r x) {s b} (m : b ∈ Ψ.sub s) :
    C (𝔉.pull D F ℓ' Φ'.of s (EndomorphismConvolution.op w e (k b))) = 𝔉.pull D F ℓ' η s (EndomorphismConvolution.op w e (k b)) := by
  have key (M : Type) [AddCommGroup M] (η : _ → _ → M) : (𝔉.pull D F (Sum.elim (fun j (z : Q × Y) => ℓ j (e z.1 z.2)) fun j z => ℓ' j z.2)
      (fun r x => η (r.map (Prod.map id Ch.Pl.fold)) (EndomorphismConvolution.tot w x)) (s.map .inr) fun z => k b (e z.1 z.2)) = 𝔉.pull D F ℓ' η s (EndomorphismConvolution.op w e (k b)) :=
    Fib.pull_eq_of_coef _ fun _ _ _ r _ => congrArg₂ η (List.map_map.trans r.map_id) (by ext; simp [Ch.Pl.coef, EndomorphismConvolution.op, Finset.smul_sum, comp_def])
  have m' : b ∈ Ψ.sub ((s.map Sum.inr).map Ch.Pl.fold) := by rw [List.map_map]; exact (s.map_id.symm ▸ m : b ∈ Ψ.sub (s.map id))
  rw [← key, ← key, (h.cylinder hf).map_pull hf m' C (by simp)]
  exact (h.cylinder hf).pull_congr hf m' fun r _ _ x m => hC _ _ m

variable [NeZero N]

theorem op_eq {t' : Test N K 𝒟' V W} (h : IsTest X S 𝔲 U t ρ 𝒮₂ 𝒮₁) (h' : IsTest X S 𝔲 U t' ρ' 𝒮₂ 𝒮₁) (hA : A = ∅ ∨ A = .univ) (lc : IsLoc n X 𝔲 𝒮₂ t)
    (hc : IsKer S 𝔲 c ρ) (hc' : IsKer S 𝔲 c' ρ') (ι : 𝒟' →+ 𝒟) (ec : ∀ r Y, Kron.IsTest (invOn N S) Y → Fix n X 𝔲 (· ∈ Y) → ι (c' r Y) = c r Y)
    (et : ∀ f ∈ 𝒮₂, ∀ x a D, t' x f a D = t x f a (ι D)) {x} (m : x ∈ BoundedChains.Bdd X n (X.sys 𝒮₂ A)) :
    op X S 𝔲 U c' t' (X.sys 𝒮₂ A) (X.sys 𝒮₁ A) x = op X S 𝔲 U c t _ _ x := by
  refine bdd_ind m (fun s f m k => ?_) fun x y a b => by simp only [map_add, a, b]
  rw [h.op_of hA hc m, h'.op_of hA hc' m, show (t' · f) = fun x a => ι.compHom' (t x f a) from funext₂ fun x a => AddMonoidHom.ext (et f m x a),
    funext ((h.isFn m).testCorrespondence_map X ι.compHom')]
  conv_lhs => rw [← List.map_id s]
  refine Fib.pull_eq_of_coef id fun l le b r o => ?_
  simp only [Prod.map_id, List.map_id]
  refine congrArg (Sys.of _ _) (funext fun a => ?_)
  have sc := isSch_apply_of_mem_sch (Ch.Pl.coef_sub (h.isPull hA) (X.isFund N N).1 m le o).1 a
  exact (vint_comp_eq_vint_map_measure (hc'.dist _) sc ι).trans (vectorValuedIntegral_congr sc (fix_coef h.1 lc m k le _ b a) (ec _))

variable (X S 𝔲 ρ c 𝒮₁ A) in
def good : AddSubgroup (sys X S 𝔲 ρ 𝒮₁ A).Ch :=
  let C := ((sys X S 𝔲 ρ 𝒮₁ A).cap (X.sys 𝒮₁ A) forget (dimX K N) (pairedIntegralPush c)).toAddMonoidHom
  (C.comp d).eqLocus (d.comp C)

namespace IsCoc
variable (hc : IsCoc n X S 𝔲 ρ c)
include hc

theorem of_good (st : ∀ g, ∀ f ∈ 𝒮₁, (fun a => f (g * a)) ∈ 𝒮₁) (r) {x : Pt N N K → 𝒟 →+ W} (k : ∀ a, Fix n X 𝔲 fun y => x (a, y)) :
    Sys.of _ r x ∈ good X S 𝔲 ρ 𝒮₁ A c := by
  obtain z | m := em' (x ∈ (sys X S 𝔲 ρ 𝒮₁ A).sub r)
  · rw [Sys.of_eq_zero (.inr (.inl z))]; exact zero_mem _
  have this (r) : cob (pairedIntegralPush c · x) r = 0 := funext fun a => (hc.cob_push m a).trans ((vectorValuedIntegral_congr (isSch_apply_of_mem_sch m a) (k a) (hc.closed _)).trans (by simp [vectorValuedIntegral₂]))
  exact (hc.isCap.cap_d (valid_sys st) (valid_base fun _ => st _) m).trans (by simp [this])

variable (h : IsTest X S 𝔲 U t ρ 𝒮₂ 𝒮₁) (hA : A = ∅ ∨ A = .univ) (lc : IsLoc n X 𝔲 𝒮₂ t)
include h hA

theorem deg : Deg 0 (op X S 𝔲 U c t (X.sys 𝒮₂ A) (X.sys 𝒮₁ A)) := fun k x m => by
  rw [h.op_eq hA hc.1]
  simpa using (hc.isCap (g := dimX K N)).deg (valid_sys h.target) h.valid₁ (((h.isPull hA).isHom (X.isFund N N).1).deg m)

include lc

theorem comm {x} (m : x ∈ BoundedChains.Bdd X n (X.sys 𝒮₂ A)) : d (op X S 𝔲 U c t (X.sys 𝒮₂ A) (X.sys 𝒮₁ A) x) = op X S 𝔲 U c t _ _ (d x) := by
  refine bdd_ind m (fun s f m k => ?_) fun x y a b => by simp only [map_add, a, b]
  have hf := (X.isFund N N).1
  rw [h.op_eq hA hc.1, LinearMap.comp_apply, LinearMap.comp_apply, ← ((h.isPull hA).isHom hf).comm, ((h.isPull hA).isCo_pull hf (Sys.isCo_of _)).desc_of m]
  exact Eq.symm (pull_mem (Z := good X S 𝔲 ρ 𝒮₁ A c) fun l le b r => hc.of_good h.target r (fix_coef h.1 lc m k le _ b))

theorem conv {Q : Type} [Fintype Q] {w : Q → Module.End R W} {e : Q → GA K N} (cv : IsConv X S 𝔲 𝒮₂ 𝒮₁ t w e 𝔲 U 𝒮) :
    ∃ H : (X.sys 𝒮₂ A).Ch →ₗ[R] (X.sys 𝒮 A).Ch, Deg 1 H ∧ ∀ s, ∀ f ∈ 𝒮₂,
    H (Sys.of _ s f) = hConv X c w e (lat X (S \ 𝔲) U) (lat X (S \ 𝔲) U) (X.sys 𝒮 A).of s (corr X S 𝔲 (t · f)) ∧
    (Gen n X f s → Sys.map _ _ id (hk w e) (op X S 𝔲 U c t (X.sys 𝒮₂ A) (X.sys 𝒮₁ A) (Sys.of _ s f)) -
      trans X c (dimX K N) (lat X (S \ 𝔲) U) (X.sys 𝒮 A).of s (fun z => ∑ i, post 𝒟 (w i) (corr X S 𝔲 (t · f) (z.1 * e i, z.2))) =
      d (H (Sys.of _ s f)) + H (d (Sys.of _ s f))) := by
  have hf := (X.isFund N N).1
  have D := h.data hA cv
  have v : (X.sys 𝒮 A).Valid := valid_base fun _ => cv.target _
  have co := Sys.isCo_of (sys X S 𝔲 ρ 𝒮 A)
  obtain ⟨dg, E⟩ := D.homotopy (n := 0) hf co (co.isHom D.valid (fun _ _ _ => Sys.of_mem (by simp)) fun _ _ _ => D.valid.d_of)
  have H₀ (s f) (m : f ∈ 𝒮₂) := (D.isCo hf co).desc_of (s := s) m
  generalize (X.sys 𝒮₂ A).desc (M := (sys X S 𝔲 ρ 𝒮 A).Ch) _ = H at dg E H₀
  let C := (sys X S 𝔲 ρ 𝒮 A).cap (X.sys 𝒮 A) forget (dimX K N) (pairedIntegralPush c)
  have hC (r x) (m : x ∈ (sys X S 𝔲 ρ 𝒮 A).sub r) : C (Sys.of _ r x) = cup (dimX K N) (fun r => (X.sys 𝒮 A).of (r.map forget)) (pairedIntegralPush c) r x :=
    hc.isCap.cap_of D.valid v m
  refine ⟨C ∘ₗ H, fun k x m => ?_, fun s f m => ⟨(congrArg C (H₀ s f m)).trans (D.natural hf co C _ (s := s) m (.id _) (fun _ _ => rfl) hC), fun k => ?_⟩⟩
  · rw [show k + 1 = k + (dimX K N + 0 + 1) + -dimX K N by omega]
    exact hc.isCap.deg D.valid v (dg m)
  replace E := congrArg C (E s f m)
  rw [map_sub, map_add] at E
  refine .trans (congrArg₂ (· - ·) ?_ ?_) (E.trans (congrArg (· + _) (?_ : H (Sys.of _ s f) ∈ good X S 𝔲 ρ 𝒮 A c)))
  · rw [h.op_of hA hc.1 m, trans, D.pull.map_pull hf (s := s) m _ fun r => ((h.cup_isCo hc.1 (Sys.isCo_of _)).lin r).zero,
      D.pull.map_pull hf (s := s) m C fun r => (congrArg _ (map_zero (EndomorphismConvolution.tot _))).trans Sys.of_zero]
    refine D.pull.pull_congr hf (s := s) m fun r _ _ x m => ?_
    simp only [hC r _ (D.sub r x m), cup]
    rw [(isMap_hecke₂ w e cv.maps hA).map_of (hc.push_mem m _), List.map_id]
    congr 1; ext a
    simp only [hk, pairedIntegralPush, EndomorphismConvolution.op, EndomorphismConvolution.tot_apply]
    rw [vint_finset_sum (hc.dist _) fun i _ => (isSch_apply_of_mem_sch m _).comp (post 𝒟 (w i) • ·) (smul_zero _)]
    exact Finset.sum_congr rfl fun i _ => (vint_addMonoidHom_comp (hc.dist _) (isSch_apply_of_mem_sch m _) (w i).toAddMonoidHom).symm
  · refine .trans ?_ (map_pull_op D hf C hC (s := s) m).symm
    unfold trans; congr 1; ext1; simp [EndomorphismConvolution.op]
  rw [H₀ s f m]
  refine ArtinSoluble.Z.K.prism_mem fun s' hs _ => pull_mem fun l le b r => hc.of_good cv.target _ fun a u hu eu y => ?_
  simp only [EndomorphismConvolution.tot_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg _ (fix_piece h.1 lc m k (fun y => X.fund N N (l.map fun j =>
    Sum.elim (fun j (z : Q × Pt N N K) => lat X (S \ 𝔲) U j (z.2.1 * e z.1, z.2.2)) (fun j z => lat X (S \ 𝔲) U j z.2) j (i, a, y)) b)
    (fun _ _ e => congrArg (X.fund N N · b) (List.map_congr_left fun j m => ?_)) _ u hu eu y)
  obtain ⟨j, mj, rfl | rfl⟩ := hs j (le m) <;> exact e j mj _

end IsCoc
end ArtinAllFields.EF.Op.TestVectors₂.Cut
