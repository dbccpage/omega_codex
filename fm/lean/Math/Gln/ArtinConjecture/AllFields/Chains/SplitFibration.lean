import Gln.ArtinConjecture.AllFields.Chains.AcyclicCarriers
import Gln.ArtinConjecture.AllFields.Chains.CapProduct
noncomputable section
open scoped Classical TensorProduct
open Function
namespace ArtinAllFields.Ch.Split
open Sys
open ArtinSoluble.Z.K hiding ExactAt cob
variable {R Γ Γ' L I I' J A A' B C C' M N : Type} [CommRing R] [Group Γ] [Group Γ'] [Group L] [AddCommGroup A] [Module R A]
  [AddCommGroup A'] [Module R A'] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup C'] [Module R C']
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {e : ℤ}

section
variable [DifferentialGrading M] [DifferentialGrading N]
@[reducible] def coneDifferentialGraded (f : M →ₗ[R] N) (e k : ℤ) : DifferentialGrading (M × N) := ⟨IsQuasiIsomorphism.cone f, fun n => (DifferentialGrading.X (n - k)).prod (DifferentialGrading.X (n - k + e + 1))⟩

omit [Module R M] in
theorem mem_cast {x : M} {i j : ℤ} (h : x ∈ DifferentialGrading.X i) (e : i = j := by omega) : x ∈ DifferentialGrading.X j := e ▸ h

theorem isDifferentialGraded_cone (hM : IsDifferentialGraded R M) (hN : IsDifferentialGraded R N) {f : M →ₗ[R] N} (hf : IsHom e f) {k : ℤ} (k0 : 0 ≤ k) (ke : e < k) :
    letI := coneDifferentialGraded f e k; IsDifferentialGraded R (M × N) := by
  let _ := coneDifferentialGraded f e k
  have D (z : M × N) : d z = (d z.1, f z.1 - d z.2) := rfl
  refine ⟨fun r z => by simp [D, hM.d_smul, hN.d_smul, smul_sub], fun r n z h => ⟨hM.smul_mem r h.1, hN.smul_mem r h.2⟩,
    fun z => by simp [D, hM.dd, hN.dd, hf.comm], fun {n z} h => ⟨mem_cast (hM.d_mem h.1), (DifferentialGrading.X _).sub_mem (mem_cast (hf.deg h.1)) (mem_cast (hN.d_mem h.2))⟩,
    ?_, fun n hn => AddSubgroup.prod_eq_bot_iff.2 ⟨hM.neg _ (by omega), hN.neg _ (by omega)⟩⟩
  let P (n : ℤ) := (hM.piece (n - k)).prod (hN.piece (n - k + e + 1))
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (A := P) (fun n => ?_) (eq_top_iff.2 fun z _ => ?_)
  · refine Disjoint.mono_right (c := LinearMap.ker ((hM.part (n - k)).prodMap (hN.part (n - k + e + 1)))) (iSup₂_le fun j hj z h => ?_) ?_
    · simp [hM.part_apply _ h.1, hN.part_apply _ h.2, hj]
    · exact LinearMap.disjoint_ker.2 fun z h => by simp [hM.part_self h.1, hN.part_self h.2]
  · rw [← Prod.fst_add_snd z]
    refine add_mem (hM.induct (p := fun x => (x, 0) ∈ iSup P) (fun n x h => ?_) (fun _ _ a b => by simpa using add_mem a b) _)
      (hN.induct (p := fun x => (0, x) ∈ iSup P) (fun n x h => ?_) (fun _ _ a b => by simpa using add_mem a b) _)
    · exact Submodule.mem_iSup_of_mem (n + k) ⟨mem_cast (j := n + k - k) h, zero_mem _⟩
    · exact Submodule.mem_iSup_of_mem (n + k - e - 1) ⟨zero_mem _, mem_cast (j := n + k - e - 1 - k + e + 1) h⟩

structure IsFam (act : L → J → J) (τ : Representation R L M) (car : List J → Submodule R M) : Prop where
  isDG : IsDifferentialGraded R M
  hom : ∀ γ, IsHom 0 (τ γ)
  mono : ∀ ⦃t s⦄, t ⊆ s → car t ≤ car s
  eqv : ∀ γ s, ∀ x ∈ car s, τ γ x ∈ car (s.map (act γ))
  part : ∀ n s, ∀ x ∈ car s, isDG.part n x ∈ car s
  full : ∀ s, s ≠ [] → ∀ y, d y ∈ car s → ∃ z, y + d z ∈ car s

structure IsLoc (τ : Representation R L M) (car : List J → Submodule R M) (τ' : Representation R L N) (car' : List J → Submodule R N)
    (f : M →ₗ[R] N) : Prop where
  eqv : ∀ γ x, f (τ γ x) = τ' γ (f x)
  mem : ∀ s, ∀ x ∈ car s, f x ∈ car' s
end

structure IsOver (Φ : Sys R Γ I A) (act : L → J → J) (q : Γ →* L) (π : I → J) (V : Submodule R A) : Prop where
  valid : Φ.Valid
  sub : ∀ s, Φ.sub s = V
  null : ∀ s, Φ.null s = ⊥
  proj : Module.Projective R V
  eqv : ∀ γ i, π (Φ.act γ i) = act (q γ) (π i)
  sq : Surjective q
  sπ : Surjective π

abbrev cov (Φ : Sys R Γ I A) (q : Γ →* L) := Φ.res q.ker.subtype
def car (Φ : Sys R Γ I A) (q : Γ →* L) (π : I → J) (s : List J) : Submodule R (cov Φ q).Ch := chainsOnVertices _ {i | π i ∈ s}

variable {Φ : Sys R Γ I A} {act : L → J → J} {q : Γ →* L} {π : I → J} {V : Submodule R A}

theorem of_mem_car {s : List I} {t : List J} (h : s.map π ⊆ t) (a : A) : (cov Φ q).of s a ∈ car Φ q π t :=
  Submodule.subset_span ⟨s, a, fun _ m => h (List.mem_map_of_mem m), rfl⟩

theorem map_mem_submodule_of_mem_car {t : List J} (f : (cov Φ q).Ch →ₗ[R] M) {P : Submodule R M}
    (h : ∀ s, s.map π ⊆ t → ∀ a ∈ Φ.sub s, f ((cov Φ q).of s a) ∈ P) : ∀ x ∈ car Φ q π t, f x ∈ P := by
  refine Submodule.span_le (p := P.comap f).2 ?_
  rintro _ ⟨s, a, m, rfl⟩
  by_cases ha : a ∈ Φ.sub s
  · exact h s (List.forall_mem_map.2 m) a ha
  · rw [of_eq_zero (Φ := cov Φ q) (.inr (.inl ha))]; exact zero_mem _

namespace IsOver
variable (h : IsOver Φ act q π V)
include h
theorem vc : (cov Φ q).Valid := h.valid.res _ Subtype.val_injective

def τ : Representation R L (cov Φ q).Ch := (h.valid.exists_deck q.ker.subtype q Subtype.val_injective (by simp) h.sq).choose

theorem τ_spec (γ) : IsHom 0 (h.τ (q γ)) ∧ ∀ s a, h.τ (q γ) ((cov Φ q).of s a) = (cov Φ q).of (s.map (Φ.act γ)) (Φ.ρ γ a) :=
  ((h.valid.exists_deck q.ker.subtype q Subtype.val_injective (by simp) h.sq).choose_spec γ).2

theorem list (γ) (s : List I) : (s.map (Φ.act γ)).map π = (s.map π).map (act (q γ)) := by simp [h.eqv]

theorem mem (s) (a : V) : a.1 ∈ (cov Φ q).sub s := (h.sub s).ge a.2

theorem isLoc {τ' : Representation R L N} {car' : List J → Submodule R N} (mono : ∀ ⦃t s⦄, t ⊆ s → car' t ≤ car' s) {f : (cov Φ q).Ch →ₗ[R] N}
    (eqv : ∀ γ s, ∀ a ∈ Φ.sub s, f ((cov Φ q).of (s.map (Φ.act γ)) (Φ.ρ γ a)) = τ' (q γ) (f ((cov Φ q).of s a)))
    (mem : ∀ s, ∀ a ∈ Φ.sub s, f ((cov Φ q).of s a) ∈ car' (s.map π)) : IsLoc h.τ (car Φ q π) τ' car' f :=
  ⟨h.sq.forall.2 fun γ => Ch.ind (fun s a m => by rw [(h.τ_spec γ).2, eqv γ s a m]) fun x y a b => by simp only [map_add, a, b],
    fun _ => map_mem_submodule_of_mem_car f fun s l a m => mono l (mem s a m)⟩

theorem isFam : IsFam act h.τ (car Φ q π) where
  isDG := h.vc.isDifferentialGraded₂
  hom := h.sq.forall.2 fun γ => (h.τ_spec γ).1
  mono _ _ l := map_mem_submodule_of_mem_car .id fun _ k a _ => of_mem_car (List.Subset.trans k l) a
  eqv := h.sq.forall.2 fun γ t => map_mem_submodule_of_mem_car _ fun s l a _ => by
    rw [(h.τ_spec γ).2]; exact of_mem_car (by rw [h.list]; exact List.map_subset _ l) _
  part n t := map_mem_submodule_of_mem_car _ fun s l a _ => by
    rw [IsDifferentialGraded.part_apply _ n (of_mem (sub_add_cancel _ 1).symm)]
    split_ifs
    exacts [of_mem_car l a, zero_mem _]
  full t ne y hy := by
    obtain ⟨i₀, m₀⟩ := h.sπ.exists.1 (List.exists_mem_of_ne_nil t ne)
    obtain ⟨fr, hfr⟩ := h.vc.exists_coord
    have inv (γ : q.ker) (i) : π ((cov Φ q).act γ i) = π i :=
      (h.eqv γ.1 i).trans (by rw [γ.2, ← q.map_one, ← h.eqv, h.valid.act_one])
    let r (i : I) : I := if π i ∈ t then i else (cov Φ q).act (fr i) i₀
    have su {s} (s') {a} (m : a ∈ Φ.sub s) : a ∈ Φ.sub s' := by rwa [h.sub] at m ⊢
    have nu {s} (s') {a} (m : a ∈ Φ.null s) : a ∈ Φ.null s' := by rwa [h.null] at m ⊢
    have mk (r : I → I) (e : ∀ γ i, r ((cov Φ q).act γ i) = (cov Φ q).act γ (r i)) : (cov Φ q).IsMap (cov Φ q) id r id :=
      ⟨e, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ => su _, fun _ _ _ _ => nu _⟩
    have m := mk r fun γ i => by simp only [r, inv, hfr, h.vc.act_mul]; split_ifs <;> rfl
    have m' := mk id fun _ _ => rfl
    have one : (cov Φ q).map (cov Φ q) id id = .id := hom_ext fun s _ a ha => by rw [m'.map_of ha]; simp
    have into (x) : (cov Φ q).map (cov Φ q) r id x ∈ car Φ q π t := by
      induction x using Ch.ind with
      | of s a ha =>
        rw [m.map_of ha]
        exact of_mem_car (List.forall_mem_map.2 (List.forall_mem_map.2 fun i _ => by simp only [r]; split_ifs; exacts [‹_›, by rwa [inv]])) _
      | add x y a b => rw [map_add]; exact add_mem a b
    have fix : d y - (cov Φ q).map (cov Φ q) r id (d y) = 0 := map_mem_submodule_of_mem_car (P := ⊥) (.id - (cov Φ q).map (cov Φ q) r id) (fun s l a ha => by
      have : s.map r = s := (List.map_congr_left fun i hi => if_pos (l (List.mem_map_of_mem hi))).trans s.map_id'
      rw [LinearMap.sub_apply, m.map_of ha, this]; exact sub_self _) _ hy
    obtain ⟨z, hz⟩ := (m.prism m' h.vc h.vc fun _ _ _ ha => ⟨su _ ha, nu _⟩).cycle (x := y - (cov Φ q).map (cov Φ q) r id y)
      (by rw [map_sub, (m.isHom h.vc h.vc).comm, fix])
    refine ⟨z, ?_⟩
    convert add_mem (into (y - (cov Φ q).map (cov Φ q) r id y)) (into y) using 1
    rw [hz, one, LinearMap.id_apply]; abel

theorem exists_section [DifferentialGrading M] {τ' : Representation R L M} {car'} (k : IsFam act τ' car') {f : M →ₗ[R] (cov Φ q).Ch} (hf : IsHom e f)
    (qi : IsQuasiIsomorphism f) (loc : IsLoc τ' car' h.τ (car Φ q π) f) :
    ∃ g H, IsLoc h.τ (car Φ q π) τ' car' g ∧ IsLoc h.τ (car Φ q π) h.τ (car Φ q π) H ∧ IsHom (-e) g ∧ Deg (0 + 1) H ∧
      ∀ x, f (g x) - x = d (H x) + H (d x) := by
  obtain ⟨j, j0, je⟩ : ∃ j, 0 ≤ j ∧ e < j := ⟨max 0 (e + 1), by omega, by omega⟩
  let _ := coneDifferentialGraded f e j
  have D (z : M × (cov Φ q).Ch) : d z = (d z.1, f z.1 - d z.2) := rfl
  have l := h.isFam
  let σ := τ'.prod h.τ
  have hσ (γ z) : σ γ z = (τ' γ z.1, h.τ γ z.2) := rfl
  let c (s : List J) := (car' s).prod (car Φ q π s)
  have mono ⦃t s⦄ (u : t ⊆ s) : c t ≤ c s := Submodule.prod_mono (k.mono u) (l.mono u)
  have ex (s) (ne : s ≠ []) (n z) (m : z ∈ c s) (deg : z ∈ DifferentialGrading.X n) (cy : d z = 0) : Bounds (c s) n z := by
    obtain ⟨u, hu, w, hw, e1, e2⟩ : ∃ u ∈ car' s, ∃ w ∈ car Φ q π s, d u = z.1 ∧ f u - d w = z.2 := by
      obtain ⟨⟨u, w⟩, rfl⟩ := (IsQuasiIsomorphism.iff_cone hf).1 qi z cy
      obtain ⟨a, ha⟩ := k.full s ne u m.1
      obtain ⟨b, hb⟩ := l.full s ne (w + f a) (by
        convert sub_mem (loc.mem s _ ha) (show f u - d w ∈ car Φ q π s from m.2) using 1
        simp only [map_add, hf.comm]; abel)
      exact ⟨_, ha, _, hb, show _ = d u by rw [map_add, k.isDG.dd, add_zero], show _ = f u - d w by simp only [map_add, hf.comm, l.isDG.dd]; abel⟩
    refine ⟨(k.isDG.part (n + 1 - j) u, l.isDG.part (n + 1 - j + e + 1) w), ⟨k.part _ _ _ hu, l.part _ _ _ hw⟩,
      ⟨k.isDG.part_mem _ _, l.isDG.part_mem _ _⟩, ?_⟩
    simp only [D, IsDifferentialGraded.d_part, hf.deg.map_part k.isDG l.isDG, add_sub_cancel_right, ← map_sub, e1, e2]
    exact Prod.ext (k.isDG.part_self (mem_cast deg.1)) (l.isDG.part_self (mem_cast deg.2))
  have ca : Φ.IsCarrier (σ.comp q) (fun s => c (s.map π)) (j - e - 1) :=
    ⟨h.valid, fun s _ => h.sub s ▸ h.proj, isDifferentialGraded_cone k.isDG l.isDG hf j0 je,
      fun γ => ⟨fun n z m => ⟨mem_cast ((k.hom _).deg m.1), mem_cast ((l.hom _).deg m.2)⟩, fun z => by
        simp only [MonoidHom.comp_apply, hσ, D, (k.hom _).comm, (l.hom _).comm, loc.eqv, map_sub]⟩,
      fun _ _ _ u => mono (List.map_subset _ u), fun γ s z m => by rw [h.list]; exact ⟨k.eqv _ _ _ m.1, l.eqv _ _ _ m.2⟩,
      fun s ne _ n _ => ex _ (by simpa) n⟩
  have co := (isCo_of (cov Φ q)).post (LinearMap.inr R M _)
  have F : Φ.IsLocal (σ.comp q) (fun s => c (s.map π)) (j - e - 1) fun s a => LinearMap.inr R M _ ((cov Φ q).of s a) :=
    ⟨co.nil, co.lin, fun s a _ => ⟨zero_mem _, of_mem (by omega)⟩, fun s a _ => ⟨zero_mem _, of_mem_car (.refl _) a⟩,
      fun γ s a _ => Prod.ext (map_zero (τ' (q γ))).symm ((h.τ_spec γ).2 s a).symm⟩
  have cl (s a) (m : a ∈ Φ.sub s) : d (LinearMap.inr R M _ ((cov Φ q).of s a)) + cob (fun s => LinearMap.inr R M _ ((cov Φ q).of s a)) s = 0 := by
    rw [← map_cob, ← h.vc.d_of m]; simp [D]
  obtain ⟨G, hG, sol, -⟩ := ca.extend (ε := 1) (n := 0) F .zero (fun s hs a _ => by simp [List.length_eq_zero_iff.1 (Nat.le_zero.1 hs), Prod.ext_iff])
    (fun s a m => by rw [one_smul, cl s a m]) (by simp) fun s hs a m => by
      obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hs
      rw [cob_zero, smul_zero, add_zero]
      exact ex _ (by simp) _ _ (F.mem _ a m) (F.deg _ a m) (by simpa only [cob_cons, cob_nil, of_nil, map_zero, sub_zero, add_zero] using cl _ a m)
  have co : (cov Φ q).IsCo G := ⟨hG.nil, hG.lin, fun s a _ m => by rw [show a = 0 from (h.null s).le m, (hG.lin s).zero],
    fun γ s a m _ => (hG.eqv γ.1 s a m).trans (by rw [MonoidHom.comp_apply, γ.2, map_one]; rfl)⟩
  have lo : IsLoc h.τ (car Φ q π) σ c ((cov Φ q).desc G) := h.isLoc mono
    (fun γ s a m => by rw [co.desc_of m, co.desc_of (h.valid.sub_act γ s a m)]; exact hG.eqv γ s a m)
    fun s a m => by rw [co.desc_of m]; exact hG.mem s a m
  have deg : Deg (j - e) ((cov Φ q).desc G) := fun n x => mem_of_deg _ fun s a m l => by rw [co.desc_of m]; exact mem_cast (hG.deg s a m)
  have eq (x) : d ((cov Φ q).desc G x) = LinearMap.inr R M _ x + (cov Φ q).desc G (d x) := by
    induction x using Ch.ind with
    | of s a m => rw [co.desc_of m, co.desc_d h.vc m, sol s a m, one_smul]
    | add x y a b => simp only [map_add, a, b]; abel
  refine ⟨.fst R _ _ ∘ₗ (cov Φ q).desc G, .snd R _ _ ∘ₗ (cov Φ q).desc G, ⟨fun γ x => congrArg Prod.fst (lo.eqv γ x), fun s x m => (lo.mem s x m).1⟩,
    ⟨fun γ x => congrArg Prod.snd (lo.eqv γ x), fun s x m => (lo.mem s x m).2⟩,
    ⟨fun n x m => mem_cast (deg m).1, fun x => (congrArg Prod.fst (eq x)).trans (zero_add _)⟩, fun n x m => mem_cast (deg m).2, fun x => ?_⟩
  have : f ((cov Φ q).desc G x).1 - d ((cov Φ q).desc G x).2 = x + ((cov Φ q).desc G (d x)).2 := congrArg Prod.snd (eq x)
  simp only [LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, sub_eq_iff_eq_add.1 this]; abel
end IsOver
end ArtinAllFields.Ch.Split
