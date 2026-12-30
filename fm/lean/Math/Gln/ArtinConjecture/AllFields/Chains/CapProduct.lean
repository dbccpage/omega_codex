import Gln.ArtinConjecture.AllFields.Chains.Orbits
import Gln.ArtinConjecture.AllFields.Chains.Shuffle
noncomputable section
open scoped Classical TensorProduct DirectSum
open Function
namespace ArtinAllFields.Ch
variable {R Γ Γ' Δ I J A B C M N P : Type} [CommRing R] [Group Γ] [Group Γ'] [Group Δ] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
open ArtinSoluble.Z.K hiding ExactAt cob

theorem LinOn.apply_cob {S : Submodule R A} {f : A → M} (h : LinOn S f) {c : List I → A} {s : List I}
    (m : ∀ t ⊆ s, t.length + 1 = s.length → c t ∈ S) : f (cob c s) = cob (fun t => f (c t)) s := by
  choose! k e using fun t u l => (⟨⟨_, m t u l⟩, rfl⟩ : ∃ x : S, c t = x)
  rw [(cob_congr e).trans (map_cob S.subtype k s).symm]
  exact (map_cob h.lm k s).trans (cob_congr fun t u l => congrArg f (e t u l).symm)

namespace CapAux
open Shuffle

theorem AW_ite_length_eq_ite_take_drop (g : ℕ) (m : List I → List I → M) (s : List I) : AlexanderWhitney (fun t u => if u.length = g + 1 then m t u else 0) s =
    if s.length ≤ g then 0 else m (s.take (s.length - g)) (s.drop (s.length - (g + 1))) := by
  induction s generalizing m with
  | nil => simp [AlexanderWhitney]
  | cons x s ih =>
    rw [AlexanderWhitney, ih]
    rcases lt_trichotomy s.length g with l | l | l
    · simp [l, l.le, l.ne]
    · simp [l]
    · rw [List.length_cons, if_neg (by omega), if_neg (by omega), if_neg (by omega), zero_add, show s.length + 1 - g = s.length - g + 1 by omega,
        show s.length + 1 - (g + 1) = s.length - (g + 1) + 1 by omega]; rfl

theorem AW_ite_length_eq_take_drop (g : ℕ) {m : List I → List I → M} (h : ∀ u, m [] u = 0) :
    AlexanderWhitney (fun t u => if u.length = g + 1 then m t u else 0) = fun s => m (s.take (s.length - g)) (s.drop (s.length - (g + 1))) := by
  ext s; simp +contextual [AW_ite_length_eq_ite_take_drop, h]

theorem leibniz (g : ℕ) (m : List I → List I → M) (h : ∀ u, m [] u = 0) (s : List I) :
    cob (fun s => m (s.take (s.length - g)) (s.drop (s.length - (g + 1)))) s = cob (m · (s.drop (s.length - (g + 1)))) (s.take (s.length - g)) -
      (-1 : ℤ) ^ (s.length - (g + 1)) • cob (m (s.take (s.length - (g + 1)))) (s.drop (s.length - (g + 1 + 1))) := by
  have k (t u) : cob₂ (fun t u => if u.length = g + 1 then m t u else 0) t u =
      (if u.length = g + 1 then cob (m · u) t else 0) - if u.length = g + 1 + 1 then (-1 : ℤ) ^ t.length • cob (m t) u else 0 := by
    rw [cob₂]; congr 1
    · split_ifs <;> simp
    · split_ifs
      · rw [cob_congr fun _ _ _ => if_pos (by omega)]
      · rw [cob_congr fun _ _ _ => if_neg (by omega)]; simp
  have := AW_cob_eq_cob_AW_add_sub (fun t u => if u.length = g + 1 then m t u else 0) s
  simp only [k] at this
  rw [AW_fun_sub, AW_ite_length_eq_take_drop g h, AW_ite_length_eq_take_drop g (by simp), AW_ite_length_eq_take_drop (g + 1) (by simp [funext h])] at this
  simpa [h] using this.symm

theorem faces (g : ℕ) (s : List I) : s.take (s.length - g) = [] ∨ s.take (s.length - g) ≠ [] ∧ (s.drop (s.length - (g + 1))).length = g + 1 := by
  simp only [ne_eq, ← List.length_eq_zero_iff, List.length_take, List.length_drop]; omega

theorem prism_comb (f g : I → J) (α : I → I) (β : J → J) (hf : ∀ i, f (α i) = β (f i)) (hg : ∀ i, g (α i) = β (g i)) (r : R) (u : List J)
    (s : List I) (le : ∀ i ∈ s, f i ∈ u ∧ g i ∈ u) {a b x : List J → M} (h : ∀ t ⊆ u, x (t.map β) = r • a t + b t) :
    prism f g x (s.map α) = r • prism f g a s + prism f g b s := by
  induction s generalizing a b x with
  | nil => simp [prism]
  | cons i s ih =>
    rw [List.forall_mem_cons] at le
    have := h (f i :: g i :: s.map g) (by simpa [List.subset_def, le.1] using fun i m => (le.2 i m).2)
    simp only [List.map_cons, prism, List.map_map, comp_def, hf, hg] at this ⊢
    rw [this, ih le.2 (x := fun t => x (β (f i) :: t)) fun t m => h (f i :: t) (by simp [m, le.1])]; module

end CapAux
open CapAux
namespace Sys
variable {Φ : Sys R Γ I A} {Ψ : Sys R Γ' J B} {π π' : I → J} {g : ℕ} {c c' : List I → A → B}

theorem IsCap.comb {q} (h : Φ.IsCap Ψ q π g c) (v : Φ.Valid) {s t γ r a b x} (k : Φ.Comb s γ r a b x) (u : t ⊆ s) (l : t.length = g + 1) :
    Ψ.Comb (s.map π) (q γ) r (c t a) (c t b) (c (t.map (Φ.act γ)) x) := by
  obtain ⟨ha, hb, z, m, n, rfl⟩ := k
  have le := v.sub_anti (List.ne_nil_of_length_pos (by omega)) u
  have k := add_mem (Submodule.smul_mem _ r ha) hb
  refine ⟨h.sub s t u l a ha, h.sub s t u l b hb, _, h.sub s t u l z m, h.null s t u l z m n, ?_⟩
  rw [h.eqv γ t l _ (le (add_mem k m)), (h.lin t l).add _ (le k) _ (le m), (h.lin t l).comb r (le ha) (le hb)]

theorem IsCap.list_act {q} (h : Φ.IsCap Ψ q π g c) (γ) (s : List I) : (s.map (Φ.act γ)).map π = (s.map π).map (Ψ.act (q γ)) := by simp [h.act]

theorem IsMap.isCocycle {q f} (h : Φ.IsMap Ψ q π f) : Φ.IsCocycle Ψ q π 0 fun _ => f :=
  have ne {s t : List I} (u : t ⊆ s) (l : t.length = 0 + 1) : s ≠ [] := by rintro rfl; simp_all
  ⟨⟨h.act, fun t l => h.lin t (ne (by simp) l), fun γ t l => h.eqv γ t (ne (by simp) l), fun s _ u l => h.sub s (ne u l),
    fun s _ u l => h.null s (ne u l)⟩, fun s t _ l a _ => by obtain ⟨i, j, rfl⟩ := List.length_eq_two.1 l; simp [cob_cons]⟩

theorem cap_eq_map (f : A → B) : Φ.cap Ψ π 0 (fun _ => f) = Φ.map Ψ π f := congrArg Φ.desc (by ext; simp [cup, -List.map_take])

theorem IsCap.isCo {q} (h : Φ.IsCap Ψ q π g c) (v : Φ.Valid) (w : Ψ.Valid) {η : List J → B → M} (k : Ψ.IsCo η) :
    Φ.IsCo (cup g (fun s => η (s.map π)) c) := by
  refine .of_comb v (by simp [cup, k.nil]) fun s _ γ r a b x e => ?_
  simp only [cup, List.length_map, ← List.map_take, ← List.map_drop]
  rcases faces g s with z | ⟨-, l⟩; simp [z, k.nil]
  rw [h.list_act]
  exact k.comb w (h.comb v e (List.drop_subset _ _) l) (List.map_subset _ (List.take_subset _ _))

theorem IsCap.cap_of {q} (h : Φ.IsCap Ψ q π g c) (v : Φ.Valid) (w : Ψ.Valid) {s a} (m : a ∈ Φ.sub s) :
    Φ.cap Ψ π g c (Φ.of s a) = Ψ.of ((s.take (s.length - g)).map π) (c (s.drop (s.length - (g + 1))) a) := (h.isCo v w Ψ.isCo_of).desc_of m

theorem IsCap.mem_take {q} (h : Φ.IsCap Ψ q π g c) (w : Ψ.Valid) {s t a n k} (m : a ∈ Φ.sub s) (ne : s.take n ≠ []) (u : t ⊆ s.drop k)
    (l : t.length = g + 1) : c t a ∈ Ψ.sub ((s.take n).map π) :=
  w.sub_anti (mt List.map_eq_nil_iff.1 ne) (List.map_subset _ (List.take_subset _ _)) (h.sub s t (List.Subset.trans u (List.drop_subset _ _)) l a m)

theorem IsCap.desc_cap {q} (h : Φ.IsCap Ψ q π g c) (v : Φ.Valid) (w : Ψ.Valid) {η : List J → B → M} (k : Ψ.IsCo η) {s a} (m : a ∈ Φ.sub s) :
    Ψ.desc η (Φ.cap Ψ π g c (Φ.of s a)) = cup g (fun s => η (s.map π)) c s a := by
  rw [h.cap_of v w m, cup]
  rcases faces g s with z | ⟨n, l⟩; simp [z, k.nil]; exact k.desc_of (h.mem_take w m n (List.Subset.refl _) l)

theorem IsCap.deg {q} (h : Φ.IsCap Ψ q π g c) (v : Φ.Valid) (w : Ψ.Valid) : Deg (-g) (Φ.cap Ψ π g c) := fun n _ => mem_of_deg _ fun s a m l => by
  rw [h.cap_of v w m]
  by_cases z : s.length - g = 0; simp [z]; exact of_mem (by simp; omega)

theorem IsCap.cap_d {q} (h : Φ.IsCap Ψ q π g c) (v : Φ.Valid) (w : Ψ.Valid) {s a} (m : a ∈ Φ.sub s) :
    Φ.cap Ψ π g c (d (Φ.of s a)) = d (Φ.cap Ψ π g c (Φ.of s a)) -
      (-1 : ℤ) ^ (s.length - (g + 1)) • Ψ.of ((s.take (s.length - (g + 1))).map π) (cob (c · a) (s.drop (s.length - (g + 1 + 1)))) := by
  refine (((h.isCo v w Ψ.isCo_of).desc_d v m).trans (leibniz g (fun t u => Ψ.of (t.map π) (c u a)) (by simp) s)).trans
    (congrArg₂ _ ((h.desc_cap v w (Ψ.isCo_of.cob w) m).trans (cob_map _ _ _)).symm (congrArg _ ?_))
  rcases faces (g + 1) s with z | ⟨n, l⟩; simp [z]
  exact ((Ψ.isCo_of.lin _).apply_cob fun t u _ => h.mem_take w m n u (by omega)).symm

theorem Valid.of_null_le (v : Φ.Valid) {s t a} (m : a ∈ Φ.null s) (u : t ⊆ s) : Φ.of t a = 0 := by
  by_cases e : t = []; simp [e]; exact of_null (v.null_anti e u m)

theorem IsCocycle.isHom {q} (h : Φ.IsCocycle Ψ q π g c) (v : Φ.Valid) (w : Ψ.Valid) : IsHom (-g) (Φ.cap Ψ π g c) := by
  refine ⟨h.1.deg v w, Ch.ind (fun s a m => ?_) fun x y a b => by simp [a, b]⟩
  rw [h.1.cap_d v w m]
  rcases faces (g + 1) s with z | ⟨n, l⟩; simp [z]
  rw [w.of_null_le (h.closed s _ (List.drop_subset _ _) l a m) (List.map_subset _ (List.take_subset _ _))]; simp

theorem IsCap.comp {L : Type} {Θ : Sys R Δ L C} {q q' π' g' k} (h' : Ψ.IsCap Θ q' π' g' k) (h : Φ.IsCap Ψ q π g c)
    (v : Φ.Valid) (w : Ψ.Valid) (u : Θ.Valid) : Φ.IsCap Θ (q' ∘ q) (π' ∘ π) (g' + g) (cup g (fun s => k (s.map π)) c) ∧
      Ψ.cap Θ π' g' k ∘ₗ Φ.cap Ψ π g c = Φ.cap Θ (π' ∘ π) (g' + g) (cup g (fun s => k (s.map π)) c) := by
  have fr {t : List I} (l : t.length = g' + g + 1) : ((t.take (t.length - g)).map π).length = g' + 1 := by simp; omega
  have bk {t : List I} (l : t.length = g' + g + 1) : (t.drop (t.length - (g + 1))).length = g + 1 := by simp; omega
  have le {t} (l) := v.sub_anti (List.ne_nil_of_length_eq_add_one (@bk t l)) (List.drop_subset _ _)
  have me {t a} (l) (m : a ∈ Φ.sub t) := h.mem_take w m (mt List.map_eq_nil_iff.2 (List.ne_nil_of_length_eq_add_one (fr l))) (List.Subset.refl _) (bk l)
  have H : Φ.IsCap Θ (q' ∘ q) (π' ∘ π) (g' + g) (cup g (fun s => k (s.map π)) c) := by
    refine ⟨by simp [h.act, h'.act], fun t l => .of_comb fun r a ha b hb => ?_, fun γ t l a m => ?_, fun s t i l a m => ?_, fun s t i l a m n => ?_⟩
    · simp only [cup]; rw [(h.lin _ (bk l)).comb r (le l ha) (le l hb), (h'.lin _ (fr l)).comb r (me l ha) (me l hb)]
    · simp only [cup, List.length_map, ← List.map_take, ← List.map_drop]
      rw [h.list_act, h.eqv γ _ (bk l) a (le l m), h'.eqv _ _ (fr l) _ (me l m)]; rfl
    · rw [← List.map_map]
      exact h'.sub _ _ (List.map_subset _ (List.Subset.trans (List.take_subset _ _) i)) (fr l) _ (h.sub s _ (List.Subset.trans (List.drop_subset _ _) i) (bk l) a m)
    · rw [← List.map_map]
      exact h'.null _ _ (List.map_subset _ (List.Subset.trans (List.take_subset _ _) i)) (fr l) _ (h.sub s _ (List.Subset.trans (List.drop_subset _ _) i) (bk l) a m)
        (h.null s _ (List.Subset.trans (List.drop_subset _ _) i) (bk l) a m n)
  refine ⟨H, hom_ext fun s _ a m => (h.desc_cap v w (h'.isCo w u Θ.isCo_of) m).trans ?_⟩
  rw [H.cap_of v u m]
  simp only [cup, List.length_map, ← List.map_take, ← List.map_drop, List.map_map, List.length_take, List.length_drop, List.take_take, List.drop_drop,
    List.drop_take, min_eq_left (Nat.sub_le _ _)]
  rw [show s.length - g - g' = s.length - (g' + g) by omega]
  by_cases z : s.length - (g' + g) = 0; simp [z]
  exact congrArg _ (congrArg₂ k (congrArg _ (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) rfl))) (congrArg₂ c (congrArg₂ _ (by omega) rfl) rfl))

theorem IsCap.cob_cup {L : Type} {Θ : Sys R Δ L C} {q q' π' g' k} (h' : Ψ.IsCap Θ q' π' g' k) (h : Φ.IsCap Ψ q π g c) (w : Ψ.Valid) {t a}
    (m : a ∈ Φ.sub t) (l : t.length = g' + g + 2) : cob (cup g (fun s => k (s.map π)) c · a) t =
      cob (k · (c (t.drop (g' + 1)) a)) ((t.take (g' + 2)).map π) + (-1 : ℤ) ^ g' • k ((t.take (g' + 1)).map π) (cob (c · a) (t.drop g')) := by
  refine .trans (cob_congr fun r _ _ => (if_neg (by rw [List.length_take]; omega)).symm)
    ((leibniz g (fun t u => if t.length = 0 then 0 else k (t.map π) (c u a)) (by simp) t).trans ?_)
  rw [show t.length - (g + 1) = g' + 1 by omega, show t.length - g = g' + 2 by omega, show t.length - (g + 1 + 1) = g' by omega, cob_map, pow_succ,
    mul_neg_one, neg_smul, sub_neg_eq_add, (h'.lin ((t.take (g' + 1)).map π) (by simp; omega)).apply_cob fun r u e =>
      h.mem_take w m (List.ne_nil_of_length_pos (by simp; omega)) u (by simp at e; omega)]
  exact congrArg₂ _ (cob_congr fun r _ e => if_neg (by simp at e; omega)) (congrArg _ (cob_congr fun _ _ _ => if_neg (by rw [List.length_take]; omega)))

theorem IsCocycle.comp {L : Type} {Θ : Sys R Δ L C} {q q' π' g' k} (h' : Ψ.IsCocycle Θ q' π' g' k) (h : Φ.IsCocycle Ψ q π g c)
    (v : Φ.Valid) (w : Ψ.Valid) (u : Θ.Valid) : Φ.IsCocycle Θ (q' ∘ q) (π' ∘ π) (g' + g) (cup g (fun s => k (s.map π)) c) ∧
      Ψ.cap Θ π' g' k ∘ₗ Φ.cap Ψ π g c = Φ.cap Θ (π' ∘ π) (g' + g) (cup g (fun s => k (s.map π)) c) := by
  refine (h'.1.comp h.1 v w u).imp_left fun H => ⟨H, fun s t i l a m => ?_⟩
  have fr (n) := List.map_subset π (List.Subset.trans (List.take_subset n _) i)
  have bk (n) := List.Subset.trans (List.drop_subset n _) i
  rw [h'.1.cob_cup h.1 w (v.sub_anti (List.ne_nil_of_length_eq_add_one l) i m) l, ← List.map_map]
  exact add_mem (h'.closed _ _ (fr _) (by simp; omega) _ (h.sub s _ (bk _) (by simp; omega) a m)) (zsmul_mem (h'.null _ _ (fr _) (by simp; omega) _
    (cob_mem fun r j e => h.sub s r (List.Subset.trans j (bk _)) (by simp at e; omega) a m) (h.closed s _ (bk _) (by simp; omega) a m)) _)

theorem IsCap.htpy {q b} (hb : Φ.IsCap Ψ q π g b) (h : Φ.IsCap Ψ q π (g + 1) c) (h' : Φ.IsCap Ψ q π (g + 1) c') (v : Φ.Valid) (w : Ψ.Valid)
    (e : ∀ s, ∀ t ⊆ s, t.length = g + 2 → ∀ a ∈ Φ.sub s, c t a - c' t a - cob (b · a) t ∈ Ψ.null (s.map π)) :
    Htpy R (-(g + 1 : ℕ)) (Φ.cap Ψ π (g + 1) c) (Φ.cap Ψ π (g + 1) c') := by
  let ε (n : ℤ) : R := (-1) ^ (n + 2 + g).toNat
  have dg (s a) : Φ.of s a ∈ DifferentialGrading.X (s.length - 1) := of_mem (by simp)
  refine htpy_of_gen (Φ.cap Ψ π g b ∘ₗ Φ.scale ε) (fun s a m => ?_) fun s _ a m => ?_
  · rw [LinearMap.comp_apply, scale_apply _ (dg s a)]
    convert hb.deg v w (v.isDifferentialGraded₂.smul_mem (ε (s.length - 1)) (dg s a)) using 2; omega
  simp only [LinearMap.comp_apply, scale_apply _ (dg s a), scale_apply _ (v.isDifferentialGraded₂.d_mem (dg s a)), map_smul, d_smul, hb.cap_d v w m, h.cap_of v w m,
    h'.cap_of v w m, ε]
  rw [show ((s.length : ℤ) - 1 + 2 + g).toNat = s.length + g + 1 by omega, show ((s.length : ℤ) - 1 - 1 + 2 + g).toNat = s.length + g by omega]
  rcases faces (g + 1) s with z | ⟨n, l⟩; simp [z, pow_succ]
  have i := List.drop_subset (s.length - (g + 1 + 1)) s
  have x := h.sub s _ i l a m
  have y := h'.sub s _ i l a m
  have := Ψ.isCo_of.comb w (γ := 1) (r := -1) (x := cob (b · a) (s.drop (s.length - (g + 1 + 1))))
    ⟨y, x, _, neg_mem (sub_mem (sub_mem x y) (cob_mem fun t u _ => hb.sub s t (List.Subset.trans u i) (by omega) a m)), neg_mem (e s _ i l a m),
      by rw [w.ρ_one]; module⟩ (List.map_subset π (List.take_subset (s.length - (g + 1)) s))
  rw [w.list_one] at this
  rw [this, show s.length + g = s.length - (g + 1) + g * 2 + 1 by simp at l; omega]
  generalize s.length - (g + 1) = j
  match_scalars <;> ring_nf <;> simp [pow_mul']

theorem IsMap.prism {q f} (h : Φ.IsMap Ψ q π f) (h' : Φ.IsMap Ψ q π' f) (v : Φ.Valid) (w : Ψ.Valid)
    (k : ∀ s, s ≠ [] → ∀ a ∈ Φ.sub s, f a ∈ Ψ.sub (s.map π ++ s.map π') ∧ (a ∈ Φ.null s → f a ∈ Ψ.null (s.map π ++ s.map π'))) :
    Htpy R 0 (Φ.map Ψ π f) (Φ.map Ψ π' f) := by
  have co : Φ.IsCo fun s a => ArtinSoluble.Z.K.prism π' π (Ψ.of · (f a)) s := .of_comb v (fun _ => rfl) fun s e γ r a b x ⟨ha, hb, z, m, n, u⟩ => by
    refine prism_comb _ _ _ _ (h'.act γ) (h.act γ) r (s.map π ++ s.map π') s (by grind) fun t => Ψ.isCo_of.comb w
      ⟨(k s e a ha).1, (k s e b hb).1, _, (k s e z m).1, (k s e z m).2 n, ?_⟩
    have k := add_mem (Submodule.smul_mem _ r ha) hb
    rw [u, h.eqv γ s e _ (add_mem k m), (h.lin s e).add _ k _ m, (h.lin s e).comb r ha hb]
  refine htpy_of_gen (Φ.desc fun s a => ArtinSoluble.Z.K.prism π' π (Ψ.of · (f a)) s) (fun s a m => ?_) fun s e a m => ?_
  · rw [co.desc_of m]; exact prism_mem fun t _ l => of_mem (by omega)
  rw [co.desc_of m, co.desc_d v m, h.map_of m, h'.map_of m, cob_prism, map_prism, add_sub_left_comm, ← prism_sub, left_eq_add]
  exact prism_mem (S := (⊥ : AddSubgroup Ψ.Ch)) fun t u l => sub_eq_zero.2 <| w.d_of <|
    w.sub_anti (List.ne_nil_of_length_eq_add_one l) (fun j m => by have := u j m; grind) (k s e a m).1

theorem IsMap.htpy_retract {q f q' f'} {σ : J → I} (h : Φ.IsMap Ψ q π f) (h' : Ψ.IsMap Φ q' σ f') (v : Φ.Valid) (hq : ∀ γ, q' (q γ) = γ)
    (k : ∀ s, s ≠ [] → ∀ a ∈ Φ.sub s, f' (f a) = a ∧ a ∈ Φ.sub (s.map (σ ∘ π) ++ s) ∧ (a ∈ Φ.null s → a ∈ Φ.null (s.map (σ ∘ π) ++ s))) :
    Htpy R 0 (Ψ.map Φ σ f' ∘ Φ.map Ψ π f) id := by
  have x : Φ.IsMap Φ id id id := ⟨by simp, fun _ _ => ⟨by simp, by simp⟩, by simp, by simp, by simp⟩
  have y : Φ.IsMap Φ id (σ ∘ π) id := ⟨by simp [h.act, h'.act, hq], x.lin, x.eqv, fun s e a m => v.sub_anti (by simpa) (by simp) (k s e a m).2.1,
    fun s e a m n => v.null_anti (by simpa) (by simp) ((k s e a m).2.2 n)⟩
  have a : Φ.map Φ id id = .id := hom_ext fun s _ a m => by simp [x.map_of m]
  have b : Φ.map Φ (σ ∘ π) id = Ψ.map Φ σ f' ∘ₗ Φ.map Ψ π f := hom_ext fun s e a m => by
    simp [y.map_of m, h.map_of m, h'.map_of (h.sub s e a m), (k s e a m).1]
  have := y.prism x v v fun s e a m => by simpa using (k s e a m).2
  rwa [a, b] at this

theorem IsMap.isEquiv_of_inverse {q f q' f'} {σ : J → I} (h : Φ.IsMap Ψ q π f) (h' : Ψ.IsMap Φ q' σ f') (v : Φ.Valid) (w : Ψ.Valid)
    (hq : ∀ γ, q' (q γ) = γ) (hq' : ∀ γ, q (q' γ) = γ)
    (k : ∀ s, s ≠ [] → ∀ a ∈ Φ.sub s, f' (f a) = a ∧ a ∈ Φ.sub (s.map (σ ∘ π) ++ s) ∧ (a ∈ Φ.null s → a ∈ Φ.null (s.map (σ ∘ π) ++ s)))
    (k' : ∀ s, s ≠ [] → ∀ a ∈ Ψ.sub s, f (f' a) = a ∧ a ∈ Ψ.sub (s.map (π ∘ σ) ++ s) ∧ (a ∈ Ψ.null s → a ∈ Ψ.null (s.map (π ∘ σ) ++ s))) :
    IsEquiv R 0 (Φ.map Ψ π f) := ⟨h.isHom v w, _, h'.isHom w v, h.htpy_retract h' v hq k, h'.htpy_retract h w hq' k'⟩

end ArtinAllFields.Ch.Sys
