import Gln.ArtinConjecture.AllFields.Chains.Orbits
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.FiniteDomination.Chains
noncomputable section
open scoped Classical
namespace ArtinAllFields.SphereSpectrum.SmithTheory.LatticePosetChains
open ArtinAllFields.Ch
open ArtinSoluble.Z.K hiding ExactAt cob
open ArtinSoluble.L.Op.FiniteDomination hiding Ch
variable {I J : Type} {ok : List I → Prop} {ok' : List J → Prop}

def IsAcyclicSubcomplex₂ (ok : List I → Prop) : Prop := ∀ n, ∀ z ∈ sp ok n, bd z = 0 → z ∈ (sp ok (n + 1)).map bd

theorem solve (anti : ∀ t s, t ⊆ s → ok s → ok t) (C : List I → List J → Prop) (mono : ∀ t s, t ⊆ s → ∀ u, C t u → C s u)
    (fill : List I → ℕ → (List J →₀ ℤ) → List J →₀ ℤ) (F : List I → List J →₀ ℤ) (ε : ℤ) (e : ℕ) (z₀)
    (hf : ∀ s, s ≠ [] → ok s → ∀ n, ∀ z ∈ sp (C s) n, bd z = 0 → fill s n z ∈ sp (C s) (n + 1) ∧ bd (fill s n z) = z)
    (h0 : z₀ ∈ sp (C []) e ∧ bd z₀ = F []) (hF : ∀ s, s ≠ [] → ok s → F s ∈ sp (C s) (s.length + e - 1) ∧ bd (F s) + ε • cob F s = 0)
    {H} (eH : H = rc z₀ fun s z => fill s (s.length + e - 1) (F s + ε • z)) (s) (o : ok s) :
    H s ∈ sp (C s) (s.length + e) ∧ bd (H s) = F s + ε • cob H s := by
  induction s using faces with
  | nil => simpa [eH, rc] using h0
  | cons s ne ih =>
    have := List.length_pos_iff.2 ne
    rw [show H s = fill s (s.length + e - 1) (F s + ε • cob H s) by rw [eH, rc_eq ne]]
    refine (hf s ne o _ _ (add_mem (hF s ne o).1 (Submodule.smul_mem _ _ (cob_mem fun t u l =>
      chainSpan_mono (ih t l (anti t s u o)).1 (mono t s u) (by omega)))) ?_).imp_left (chainSpan_mono · (fun _ => id) (by omega))
    rw [map_add, map_smul, map_cob bd, cob_congr fun t u l => (ih t l (anti t s u o)).2, cob_add, cob_smul, cob_cob, smul_zero, add_zero]
    exact (hF s ne o).2

theorem ex_eq {A : Type} [AddCommGroup A] {f g : List I → A} {z n} (m : z ∈ sp ok n) (h : ∀ s, ok s → f s = g s) : ex f z = ex g z :=
  ex_congr fun t q => h t (m q).1

theorem of_htpy {f g : I → J} (H : List I → List J →₀ ℤ) {z n} (m : z ∈ sp ok n) (cl : bd z = 0)
    (h : ∀ s, ok s → H s ∈ sp ok' (s.length + 1) ∧ bd (H s) = dl (s.map f) - dl (s.map g) - cob H s) :
    mp f z ∈ (sp ok' (n + 1)).map bd ↔ mp g z ∈ (sp ok' (n + 1)).map bd := by
  rw [← sub_add_cancel (mp f z) (mp g z)]
  refine Submodule.add_mem_iff_right _ ⟨ex H z, ex_mem m fun s o l => l ▸ (h s o).1, ?_⟩
  rw [map_ex, ex_eq m fun s o => (h s o).2, ex_sub, ex_sub, ← ex_bd, cl, map_zero, sub_zero]; rfl

section poset
variable {G P : Type} [One G] [PartialOrder P] {A B : Set P} {z : List (Vx G P) →₀ ℤ} {n : ℕ}

def SharesPointIn (A : Set P) (s : List (Vx G P)) : Prop := ∃ x ∈ A, Shares s x

theorem exists_boundary_of_contiguous (f : Vx G P → Vx G P) (m : z ∈ sp (SharesPointIn A) n) (cl : bd z = 0) (le : A ⊆ B) (h : ∀ v, ∀ x ∈ A, x ∈ v.fl → x ∈ (f v).fl)
    (b : mp f z ∈ (sp (SharesPointIn B) (n + 1)).map bd) : z ∈ (sp (SharesPointIn B) (n + 1)).map bd := by
  rw [← mp_id (z := z)]
  refine (of_htpy (prism (fun x => x) f dl) m cl fun s ⟨x, a, q⟩ => ⟨prism_mem fun t i l => delta_mem_span ⟨x, le a, fun v k => ?_⟩ l,
    by rw [map_prism bd, cob_prism]; simp⟩).1 b
  · obtain ⟨u, r, rfl | rfl⟩ := i v k
    exacts [q _ r, h _ x a (q _ r)]

theorem of_star (f : Vx G P → Vx G P) (m : z ∈ sp (SharesPointIn A) n) (cl : bd z = 0) {c} (hc : c ∈ B) (h : ∀ v, ∀ x ∈ A, x ∈ v.fl → c ∈ (f v).fl) :
    mp f z ∈ (sp (SharesPointIn B) (n + 1)).map bd :=
  have : mp f z ∈ sp (Shares · c) n := ex_mem m fun s ⟨x, a, q⟩ l => delta_mem_span (List.forall_mem_map.2 fun v k => h v x a (q v k)) (by simpa)
  ⟨ArtinSoluble.L.Op.FiniteDomination.cone ⟨1, {c}, by simp⟩ (mp f z), ex_mem this fun s q l => delta_mem_span ⟨c, hc, List.forall_mem_cons.2 ⟨rfl, q⟩⟩ (by simpa),
    bd_cone (by rw [bd_mp, cl, map_zero])⟩

theorem acyclic_Iic (c : P) : IsAcyclicSubcomplex₂ (SharesPointIn (G := G) (.Iic c)) := fun _ _ m cl =>
  exists_boundary_of_contiguous (fun v => ⟨1, insert c (v.fl ∩ .Iic c), (v.chain.mono Set.inter_subset_left).insert fun _ q _ => .inr q.2⟩) m cl le_rfl
    (fun _ _ a q => .inr ⟨q, a⟩) (of_star _ m cl (c := c) le_rfl fun _ _ _ _ => .inl rfl)

variable [WellFoundedLT P]

theorem of_le {φ ψ : P →o P} (le : φ ≤ ψ) (m : z ∈ sp (SharesPointIn .univ) n) (cl : bd z = 0) :
    mp (Vx.map id φ) z ∈ (sp (SharesPointIn .univ) (n + 1)).map bd ↔ mp (Vx.map id ψ) z ∈ (sp (SharesPointIn .univ) (n + 1)).map bd := by
  let C (s : List (Vx G P)) := SharesPointIn (G := G) {y | ∀ x, Shares s x → y ≤ ψ x}
  have least (s) (ne : s ≠ []) (o : SharesPointIn .univ s) : ∃ x, Shares s x ∧ C s = SharesPointIn (.Iic (ψ x)) := by
    obtain ⟨x, a, b⟩ := exists_minimal_of_wellFoundedLT (Shares s) (o.imp fun _ => And.right)
    obtain ⟨v, k⟩ := s.exists_mem_of_ne_nil ne
    exact ⟨x, a, congrArg SharesPointIn (Set.ext fun y => ⟨(· x a), fun l u q => le_trans l (ψ.mono ((v.chain.total (a v k) (q v k)).elim id (b q)))⟩)⟩
  have acy (s) (ne : s ≠ []) (o : SharesPointIn .univ s) : ∀ n, ∀ z ∈ sp (C s) n, bd z = 0 → ∃ w ∈ sp (C s) (n + 1), bd w = z := by
    obtain ⟨x, -, e⟩ := least s ne o
    rw [e]; exact acyclic_Iic _
  choose! fill hf using acy
  have key := solve (ok := SharesPointIn .univ) (fun t s u ⟨x, a, q⟩ => ⟨x, a, fun v k => q v (u k)⟩) C
    (fun t s u _ ⟨y, a, q⟩ => ⟨y, fun x r => a x fun v k => r v (u k), q⟩) fill
    (fun s => dl (s.map (Vx.map id φ)) - dl (s.map (Vx.map id ψ))) (-1) 1 0 hf (by simp) (fun s ne o => ⟨by
      obtain ⟨x, q, e⟩ := least s ne o
      rw [e]
      exact sub_mem (delta_mem_span ⟨φ x, le x, List.forall_mem_map.2 fun v k => ⟨x, q v k, rfl⟩⟩ (by simp))
        (delta_mem_span ⟨ψ x, le_rfl, List.forall_mem_map.2 fun v k => ⟨x, q v k, rfl⟩⟩ (by simp)), by simp [cob_sub, cob_map]⟩) rfl
  generalize rc (I := Vx G P) (0 : List (Vx G P) →₀ ℤ) _ = H at key
  exact of_htpy H m cl fun s o => ⟨chainSpan_mono (key s o).1 (fun _ ⟨x, _, q⟩ => ⟨x, trivial, q⟩) rfl, by rw [(key s o).2]; module⟩

theorem acyclic_of_zigzag_contraction (h : ∀ A : Finset P, ∃ (φ ψ : P →o P) (c : P), Relation.EqvGen (· ≤ ·) φ ψ ∧ ∀ x ∈ A, φ x = x ∧ ψ x = c) :
    IsAcyclicSubcomplex₂ (SharesPointIn (G := G) (P := P) .univ) := fun n z m cl => by
  choose x hx using fun t : z.support => (m t.2).1
  obtain ⟨φ, ψ, c, e, k⟩ := h (Finset.univ.image x)
  have m' : z ∈ sp (SharesPointIn (Finset.univ.image x : Finset P)) n := fun t q => ⟨⟨x ⟨t, q⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), (hx ⟨t, q⟩).2⟩, (m q).2⟩
  refine exists_boundary_of_contiguous (Vx.map id φ) m' cl le_top (fun _ x a q => ⟨x, q, (k x a).1⟩)
    (Iff.mpr ?_ (of_star (Vx.map id ψ) m' cl (Set.mem_univ c) fun _ x a q => ⟨x, q, (k x a).2⟩))
  clear k
  induction e with
  | rel _ _ l => exact of_le l m cl
  | refl => rfl
  | symm _ _ _ a => exact a.symm
  | trans _ _ _ _ _ a b => exact a.trans b
end poset

variable {R Γ A : Type} [CommRing R] [Group Γ] [AddCommGroup A] [Module R A] {Φ : Sys R Γ I A} {Ψ : Sys R Γ J A} {ρ : Γ → A → A}
  {𝒮 : Submodule R A} {F : List I → List J →₀ ℤ} {e : ℕ}

structure Res (Φ : Sys R Γ I A) (ok : List I → Prop) (ρ : Γ → A → A) (𝒮 : Submodule R A) : Prop where
  valid : Φ.Valid
  ρ_eq : Φ.ρ = ρ
  sub : ∀ s a, a ∈ Φ.sub s ↔ a = 0 ∨ ok s ∧ a ∈ 𝒮
  null : ∀ s, ∀ a ∈ Φ.null s, a = 0
  nil : ok []
  anti : ∀ t s, t ⊆ s → ok s → ok t
  act : ∀ γ s, ok s → ok (s.map (Φ.act γ))
  acy : IsAcyclicSubcomplex₂ ok

structure IsOp (Φ : Sys R Γ I A) (Ψ : Sys R Γ J A) (ok : List I → Prop) (ok' : List J → Prop) (e : ℕ) (F : List I → List J →₀ ℤ) : Prop where
  nil : F [] = if e = 0 then dl [] else 0
  mem : ∀ s, ok s → F s ∈ sp ok' (s.length + e)
  eqv : ∀ γ s, F (s.map (Φ.act γ)) = mp (Ψ.act γ) (F s)

theorem Res.mem (h : Res Φ ok ρ 𝒮) {s a} (o : ok s) (m : a ∈ 𝒮) : a ∈ Φ.sub s := (h.sub s a).2 (.inr ⟨o, m⟩)
theorem Res.d_ex (h : Res Φ ok ρ 𝒮) {z n a} (o : z ∈ sp ok n) (m : a ∈ 𝒮) : d (ex (Φ.of · a) z) = ex (Φ.of · a) (bd z) :=
  (map_ex (d (M := Φ.Ch)).toIntLinearMap _ _).trans ((ex_eq o fun _ q => h.valid.d_of (h.mem q m)).trans (ex_bd _ _).symm)

variable (h : Res Φ ok ρ 𝒮) (k : Res Ψ ok' ρ 𝒮)
include h k

theorem Res.solve (F : List I → List J →₀ ℤ) (ε : ℤ) (e : ℕ) (nil : F [] = 0) (eqv : ∀ γ s, F (s.map (Φ.act γ)) = mp (Ψ.act γ) (F s))
    (hF : ∀ s, ok s → F s ∈ sp ok' (s.length + e - 1) ∧ bd (F s) + ε • cob F s = 0) :
    ∃ H, IsOp Φ Ψ ok ok' e H ∧ ∀ s, ok s → bd (H s) = F s + ε • cob H s := by
  have acy : ∀ n, ∀ z ∈ sp ok' n, bd z = 0 → ∃ w ∈ sp ok' (n + 1), bd w = z := k.acy
  choose! fill hf using acy
  obtain ⟨g, hg⟩ := h.valid.exists_coord
  have mv (γ) {z n} (m : z ∈ sp ok' n) : mp (Ψ.act γ) z ∈ sp ok' n := ex_mem m fun s o l => delta_mem_span (k.act γ s o) (by simpa)
  have key := LatticePosetChains.solve h.anti (fun _ => ok') (fun _ _ _ _ => id)
    (fun s n z => s.head?.elim 0 fun x => mp (Ψ.act (g x)) (fill n (mp (Ψ.act (g x)⁻¹) z))) F ε e (if e = 0 then dl [] else 0) (by
      rintro (_ | ⟨x, s⟩) ne - n z m cl
      · exact (ne rfl).elim
      obtain ⟨a, b⟩ := hf n _ (mv (g x)⁻¹ m) (by rw [bd_mp, cl, map_zero])
      exact ⟨mv _ a, by simp [bd_mp, b, mp_mp, ← k.valid.act_mul, k.valid.act_one, mp_id]⟩)
    (by split_ifs with q; exacts [⟨delta_mem_span k.nil q.symm, by simp [nil]⟩, by simp [nil]]) (fun s _ => hF s) rfl
  refine ⟨_, ⟨?_, fun s o => (key s o).1, fun γ => ?_⟩, fun s o => (key s o).2⟩
  · rfl
  refine rc_map _ _ (by split_ifs <;> simp) fun x s z => ?_
  rw [eqv]
  simp [hg, mp_mp, ← k.valid.act_mul]

theorem IsOp.isCo (f : IsOp Φ Ψ ok ok' e F) : Φ.IsCo fun s a => ex (Ψ.of · a) (F s) := by
  refine .of_comb h.valid (fun a => by rw [f.nil]; split_ifs <;> simp) ?_
  rintro s - γ r a b _ ⟨ma, mb, z, -, z0, rfl⟩
  obtain rfl := h.null s z z0
  rw [h.sub] at ma mb
  by_cases o : ok s
  swap; · simp only [o, false_and, or_false] at ma mb; simp [ma, mb, (h.valid.lin γ).map_zero, ex, Finsupp.linearCombination_apply]
  replace ma : a ∈ 𝒮 := ma.elim (· ▸ zero_mem _) (·.2)
  replace mb : b ∈ 𝒮 := mb.elim (· ▸ zero_mem _) (·.2)
  rw [f.eqv, mp, map_ex, h.ρ_eq, ← k.ρ_eq, ex_eq (g := fun t => r • Ψ.of t a + Ψ.of t b) (f.mem s o) fun t q => ?_]
  · simp [ex, Finsupp.linearCombination_apply, Finsupp.smul_sum, smul_comm r]
  rw [extend_delta]
  exact Ψ.isCo_of.comb k.valid ⟨k.mem q ma, k.mem q mb, 0, zero_mem _, zero_mem _, rfl⟩ (List.Subset.refl t)

omit k in
theorem IsOp.deg (f : IsOp Φ Ψ ok ok' e F) {s a n} (m : a ∈ Φ.sub s) (l : (s.length : ℤ) + e = n + 1) : ex (Ψ.of · a) (F s) ∈ DifferentialGrading.X n := by
  rcases (h.sub s a).1 m with rfl | ⟨o, -⟩
  · simp [ex, Finsupp.linearCombination_apply]
  · exact ex_mem (S := (DifferentialGrading.X n).toIntSubmodule) (f.mem s o) fun t _ q => Sys.of_mem (by omega)

omit k in
theorem IsOp.htpy {F} (f : IsOp Φ Φ ok ok 0 F) (cl : ∀ s, ok s → bd (F s) = cob F s) (T : Φ.Ch →ₗ[R] Φ.Ch)
    (hT : ∀ s, ok s → ∀ a ∈ 𝒮, T (Φ.of s a) = ex (Φ.of · a) (F s)) : Htpy R 0 T id := by
  obtain ⟨H, g, e⟩ := h.solve h (fun s => F s - dl s) (-1) 1 (by simp [f.nil]) (by simp [f.eqv]) fun s o =>
    ⟨sub_mem (f.mem s o) (delta_mem_span o rfl), by simp [cl s o, cob_sub]⟩
  have c := g.isCo h h
  refine Sys.htpy_of_gen (f' := .id) (Φ.desc fun s a => ex (Φ.of · a) (H s)) (fun s a m => ?_) fun s _ a m => ?_
  · rw [c.desc_of m]; exact g.deg h m (by simp)
  rcases (h.sub s a).1 m with rfl | ⟨o, q⟩
  · simp
  rw [c.desc_of m, c.desc_d h.valid m, h.d_ex (g.mem s o) q, e s o, hT s o a q]
  simp [map_cob]

theorem Res.isEquiv (π : I → J) (act : ∀ γ i, π (Φ.act γ i) = Ψ.act γ (π i)) (o : ∀ s, ok s → ok' (s.map π)) : IsEquiv R 0 (Φ.map Ψ π id) := by
  have mπ : Φ.IsMap Ψ id π id := ⟨act, fun _ _ => ⟨by simp, by simp⟩, by simp [h.ρ_eq, k.ρ_eq],
    fun s _ a m => (k.sub ..).2 (((h.sub ..).1 m).imp_right (.imp_left (o s))), fun s _ a _ m => by simp [h.null s a m]⟩
  obtain ⟨F, f, e⟩ := k.solve h (fun _ => 0) 1 0 rfl (by simp) (by simp)
  simp only [zero_add, one_smul] at e
  have c := f.isCo k h
  let T := Ψ.desc fun s a => ex (Φ.of · a) (F s)
  refine ⟨mπ.isHom h.valid k.valid, T, c.isHom k.valid (fun s a m => f.deg k m (by simp)) fun s _ a m => ?_, ?_, ?_⟩
  · rcases (k.sub s a).1 m with rfl | ⟨o, q⟩
    · simp [ex, Finsupp.linearCombination_apply]
    · rw [h.d_ex (f.mem s o) q, e s o, map_cob]
  · refine IsOp.htpy h (F := fun s => F (s.map π)) ⟨f.nil, fun s q => by simpa using f.mem _ (o s q), by simp [← f.eqv, Function.comp_def, act]⟩
      (fun s q => by rw [e _ (o s q), cob_map]) (T ∘ₗ Φ.map Ψ π id) fun s q a m => ?_
    rw [LinearMap.comp_apply, mπ.map_of (h.mem q m)]; exact c.desc_of (k.mem (o s q) m)
  · refine IsOp.htpy k (F := fun s => mp π (F s)) ⟨by simp [f.nil], fun s q => ex_mem (f.mem s q) fun t q l => delta_mem_span (o t q) (by simpa),
      by simp [f.eqv, mp_mp, act]⟩ (fun s q => by rw [bd_mp, e s q, map_cob]) (Φ.map Ψ π id ∘ₗ T) fun s q a m => ?_
    rw [LinearMap.comp_apply, c.desc_of (k.mem q m), mp, map_ex (ex _)]
    exact (map_ex (Φ.map Ψ π id).toAddMonoidHom.toIntLinearMap _ _).trans (ex_eq (f.mem s q) fun t q => by simpa using mπ.map_of (h.mem q m))

end ArtinAllFields.SphereSpectrum.SmithTheory.LatticePosetChains
