import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Linear.Germs
import Gln.ArtinConjecture.AllFields.Chains.Shuffle
noncomputable section
open scoped Classical
namespace ArtinAllFields.SphereSpectrum.PerfectRings.PerfectRingPrimitives
open ArtinSoluble.Z.K (cob cob_cons cob_map map_cob cob_congr cob_apply cob_add cob_sub cob_smul cob_comm cob_cob cob_zero)
open Kron (IsTest IsDist smallTestSets)
open Filter Ch.Shuffle
variable {Γ Z X k C : Type} [Group Γ] [Field k] [AddCommGroup Z] [AddCommGroup C] [Module k C]

theorem eqv_rec (ρ : Γ → Z →+ Z) (mul : ∀ γ δ z, ρ (γ * δ) z = ρ γ (ρ δ z)) (Q : List Γ → Z → Z → Prop)
    (inv : ∀ γ s z z', Q s z z' → Q (List.map (γ * ·) s) (ρ γ z) (ρ γ z')) (z₀) (fix : ∀ γ, ρ γ z₀ = z₀) (nil : Q [] z₀ 0) (n : ℕ)
    (step : ∀ w (s : List Γ), s ≠ [] → s.length ≤ n → (∀ t : List Γ, t.length + 1 = s.length → Q t (w t) (cob w t)) → ∃ z, Q s z (cob w s)) :
    ∃ w : List Γ → Z, w [] = z₀ ∧ (∀ γ s, w (List.map (γ * ·) s) = ρ γ (w s)) ∧ ∀ s : List Γ, s.length ≤ n → Q s (w s) (cob w s) := by
  induction n with
  | zero => exact ⟨fun _ => z₀, rfl, by simp [fix], by simpa⟩
  | succ n ih =>
    obtain ⟨w, w0, e, q⟩ := ih fun w s a l => step w s a (by omega)
    choose! z hz using fun (s : List Γ) (l : s.length = n + 1) => step w s (by rintro rfl; simp at l) l.le fun t _ => q t (by omega)
    refine ⟨fun s => if s.length = n + 1 then ρ (s.headD 1) (z (s.map ((s.headD 1)⁻¹ * ·))) else w s, by simpa, fun γ s => ?_, fun s l => ?_⟩
    · simp only [List.length_map, e, apply_ite (ρ γ)]
      cases s <;> simp [mul, Function.comp_def, mul_assoc]
    rw [cob_congr (c' := w) fun t _ _ => if_neg (by omega)]
    dsimp only; split_ifs with a; swap; exact q s (by omega)
    generalize s.headD 1 = γ
    have := inv γ _ _ _ (hz (s.map (γ⁻¹ * ·)) (by simpa))
    simp only [map_cob, ← e, cob_map] at this
    simpa [Function.comp_def] using this

theorem exists_forms (ρ : Representation k Γ C) (d : C →ₗ[k] C) (S : Submodule k C) (N : List Γ → Submodule k C) (hd : ∀ γ c, ρ γ (d c) = d (ρ γ c))
    (hS : ∀ γ, ∀ c ∈ S, ρ γ c ∈ S) (hN : ∀ γ s, ∀ c ∈ N (List.map (γ * ·) s), ρ γ⁻¹ c ∈ N s) (dS : ∀ c ∈ S, d c ∈ S)
    (m : C →ₗ[k] k) (fix : ∀ γ, ∀ c ∈ S, m (ρ γ c) = m c) (mN : ∀ c ∈ N [], m c = 0) (md : ∀ c, m (d c) = 0) (n : ℕ)
    (ex : ∀ s : List Γ, s ≠ [] → s.length ≤ n → ∀ c ∈ S, d c ∈ N s → ∃ b ∈ S, ∀ t ⊆ s, t.length + 1 = s.length → c - d b ∈ N t) :
    ∃ w : List Γ → C →ₗ[k] k, ∀ c ∈ S, w [] c = m c ∧ (∀ γ s, w (List.map (γ * ·) s) (ρ γ c) = w s c) ∧
      ∀ s : List Γ, s.length ≤ n → (c ∈ N s → w s c = 0) ∧ w s (d c) = cob (w · c) s := by
  have ap (w : List Γ → S →ₗ[k] k) (s c) : cob w s c = cob (w · c) s := map_cob (LinearMap.applyₗ (R := k) c) w s
  have key := eqv_rec (Z := S →ₗ[k] k) (fun γ : Γ => ((ρ γ⁻¹).restrict (hS _)).dualMap.toAddMonoidHom) (fun _ _ _ => by ext; simp [LinearMap.restrict_apply])
    (fun s z z' => ∀ c : S, (c.1 ∈ N s → z c = 0) ∧ z (d.restrict dS c) = z' c)
    (fun γ s z z' q c => ⟨fun a => (q _).1 (hN _ _ _ a), .trans (by exact congrArg z (Subtype.ext (hd γ⁻¹ c))) (q ((ρ γ⁻¹).restrict (hS _) c)).2⟩) (m ∘ₗ S.subtype)
    (fun γ => LinearMap.ext fun c => fix _ _ c.2) (fun c => ⟨mN c, md c⟩) n fun w s ne l q => ?_
  · obtain ⟨w, w0, e, q⟩ := key
    choose v hv using fun s => LinearMap.exists_extend (w s)
    obtain rfl := funext hv
    exact ⟨v, fun c a => ⟨LinearMap.congr_fun w0 ⟨c, a⟩, fun γ s => by simpa using LinearMap.congr_fun (e γ s) ⟨_, hS γ c a⟩,
      fun s l => by simpa [ap] using q s l ⟨c, a⟩⟩⟩
  obtain ⟨z, e⟩ : cob w s ∈ LinearMap.range ((N s).mkQ ∘ₗ d ∘ₗ S.subtype).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro c z
    obtain ⟨b, a, e⟩ := ex s ne l c c.2 (by simpa using z)
    rw [ap, cob_congr (c' := (cob w · ⟨b, a⟩)) fun t u l => ?_, ← ap, cob_cob]; rfl
    rw [← (q t l _).2, ← sub_eq_zero, ← map_sub]; exact (q t l _).1 (e t u l)
  exact ⟨z ∘ₗ (N s).mkQ ∘ₗ S.subtype, fun c => ⟨fun a => by simp [(Submodule.Quotient.mk_eq_zero _).2 a], LinearMap.congr_fun e c⟩⟩

variable [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]

structure IsGen (O : Set X) (W : List Γ → Set X) : Prop where
  isOpen : ∀ s, IsOpen (W s)
  anti : ∀ {t s}, t ⊆ s → W s ⊆ W t
  cone : ∀ y ∈ O, ∀ T : Finset (List Γ), ∃ b, ∀ s ∈ T, y ∈ W s → y ∈ W (b :: s)

variable {O : Set X} {W : List Γ → Set X}

omit [Group Γ] in
theorem IsGen.exact (h : IsGen O W) (x : List Γ → Set X → k) (d : ∀ s, IsDist O (x s)) (cl : ∀ s U, IsTest O U → U ⊆ W s → cob (x · U) s = 0) (o : IsOpen O) :
    ∃ v : List Γ → Set X → k, (∀ s, IsDist O (v s)) ∧ ∀ s U, IsTest O U → U ⊆ W s → cob (v · U) s = x s U := by
  let z : List Γ → List Γ →₀ ℤ := cob (Finsupp.single · 1)
  have lc {M : Type} [AddCommGroup M] (f : List Γ → M) (s) : Finsupp.linearCombination ℤ f (z s) = cob f s := by simp [z, map_cob]
  have key := Kron.Lin.exists_of_germs (O := O) W z x (fun y => Sum.elim (fun s => if y ∈ W s then 0 else Finsupp.applyAddHom s)
    fun s => (Finsupp.applyAddHom s).comp (Finsupp.linearCombination ℤ z).toAddMonoidHom) h.isOpen (fun s => (d s).mono Set.inter_subset_left) ?_ ?_ ?_ ?_
  · obtain ⟨v, a, b⟩ := key
    exact ⟨fun s U => v U (.single s 1), fun _ => a _, fun s U t u => (map_cob ..).symm.trans (b s U t u)⟩
  · intro w
    obtain ⟨B, b⟩ := (((w.finite_range.union (Finsupp.linearCombination ℤ z w).finite_range).insert 0).image abs).bddAbove
    refine ⟨B, fun y j => b (Set.mem_image_of_mem _ ?_)⟩
    rcases j with s | s <;> by_cases a : y ∈ W s <;> simp [a]
  · rintro y - (t | t) s m; swap; simp [lc, show cob z s = 0 from cob_cob]
    rw [Sum.elim_inl]; split_ifs with a; rfl
    exact (map_cob ..).trans ((cob_congr fun r u _ => Finsupp.single_eq_of_ne (by rintro rfl; exact a (h.anti u m))).trans cob_zero)
  · intro y hy Q q w e
    obtain ⟨b, hb⟩ := h.cone y hy w.support
    have a : Finsupp.linearCombination ℤ z w = 0 := Finsupp.ext fun s => e (.inr s)
    have c : Finsupp.linearCombination ℤ (fun s => z (b :: s)) = .id - Finsupp.linearCombination ℤ (fun s => Finsupp.single (b :: s) (1 : ℤ)) ∘ₗ Finsupp.linearCombination ℤ z := by
      ext s : 2; simp [lc]; rfl
    have : Finsupp.linearCombination ℤ (fun s => z (b :: s)) w ∈ Q :=
      sum_mem fun s m => zsmul_mem (q _ (hb s m (by_contra fun n => Finsupp.mem_support_iff.1 m (by simpa [n] using e (.inl s))))) _
    simpa [c, a] using this
  · intro y hy
    choose b hb using h.cone y hy
    let M := Germ (smallTestSets y) k
    let q : (Finset (List Γ) → M) →+ Germ (atTop (α := Finset (List Γ))) M := Germ.coeAddHom _
    obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (K := k) (V := M) ⟨⟨fun m => q fun _ => m, fun _ _ => rfl⟩, fun _ _ => rfl⟩
      (LinearMap.ker_eq_bot.2 fun _ _ => Germ.const_inj.1)
    refine ⟨(Finsupp.linearCombination ℤ fun s => L (q fun T => Germ.coeAddHom (smallTestSets y) (x (b T :: s)))).toAddMonoidHom, fun s m => ?_⟩
    rw [LinearMap.toAddMonoidHom_coe, lc, ← map_cob, ← map_cob]
    refine .trans (congrArg L (Germ.coe_eq.2 ((eventually_ge_atTop {s}).mono fun T l => ?_))) (LinearMap.congr_fun hL _)
    rw [cob_apply, ← map_cob]
    refine Germ.coe_eq.2 ?_
    filter_upwards [Kron.eventually_isTest (o.mem_nhds hy), Kron.eventually_isTest ((h.isOpen _).mem_nhds (hb T s (by simpa using l) m))] with U t u
    rw [cob_apply]; exact (sub_eq_zero.1 (cl _ U t u.sub)).symm

theorem IsGen.edge (h : IsGen O W) (o : IsOpen O) (α : Γ → X ≃ₜ X) (mul : ∀ γ δ y, α (γ * δ) y = α γ (α δ y)) (αO : ∀ γ, Set.MapsTo (α γ) O O)
    (αW : ∀ γ s, Set.MapsTo (α γ) (W s) (W (s.map (γ * ·)))) (χ : Γ →* k) (g : ℕ) (u : List Γ → List Γ → Set X → k) (d : ∀ r s, IsDist O (u r s))
    (nil : ∀ r U, IsTest O U → u r [] U = 0) (eqv : ∀ γ r s U, IsTest O U → χ γ * u (List.map (γ * ·) r) (List.map (γ * ·) s) (α γ '' U) = u r s U)
    (cl : ∀ (r s : List Γ) U, s ≠ [] → r.length + s.length = g + 1 → IsTest O U → U ⊆ W r → cob₂ (u · · U) r s = 0) :
    ∃ b : List Γ → Set X → k, b [] = 0 ∧ (∀ s, IsDist O (b s)) ∧ (∀ γ s U, χ γ * b (List.map (γ * ·) s) (α γ '' U) = b s U) ∧
      (∀ s : List Γ, s.length + 1 ≠ g → b s = 0) ∧ ∀ (s : List Γ) U, s.length = g → IsTest O U → U ⊆ W [] → u [] s U = cob (b · U) s := by
  have key := eqv_rec (Z := List Γ → Set X → k) (fun γ : Γ => .mk' (fun z r U => χ γ⁻¹ * z (r.map (γ⁻¹ * ·)) (α γ⁻¹ '' U)) fun _ _ => funext₂ fun _ _ => mul_add ..)
    (fun γ δ z => by ext r U; simp [Function.comp_def, mul_assoc, mul, Set.image_image, mul_left_comm])
    (fun s z z' => (∀ r, IsDist O (z r)) ∧ ∀ (r : List Γ) U, r.length + s.length = g → IsTest O U → U ⊆ W r → u r s U = cob (z · U) r - (-1 : ℤ) ^ r.length • z' r U)
    ?_ 0 (fun _ => map_zero _) ⟨fun _ => .zero, fun r U _ t _ => by simp [nil r U t]⟩ g fun w s ne _ q => ?_
  · obtain ⟨w, w0, e, q⟩ := key
    refine ⟨fun s => if s.length + 1 = g then -w s [] else 0, by simp [w0], fun s => ?_, fun γ s U => ?_, fun _ n => if_neg n, fun s U l t m => ?_⟩
    · dsimp only; split_ifs; exacts [((q s (by omega)).1 _).neg, .zero]
    · simp only [List.length_map]; split_ifs; swap; simp
      simpa [Function.comp_def] using (congrFun₂ (e γ⁻¹ (s.map (γ * ·))) [] U).symm
    · rw [(q s l.le).2 [] U (by simpa) t m, cob_congr (s := s) (c' := (-w · [] U))]
      exacts [by simp [cob_apply, ArtinSoluble.Z.K.cob_neg], fun _ _ a => by simp [a, l]]
  · refine fun γ s z z' q => ⟨fun r => ((q.1 _).image _ (αO _)).const_mul _, fun r U l t m => ?_⟩
    rw [← eqv γ⁻¹ _ _ U t, List.map_map, List.map_id'' (f := _ ∘ _) (by simp), q.2 _ _ (by simpa using l) (t.image _ (αO _)) ((αW _ r).mono_left m).image_subset]
    simp only [AddMonoidHom.mk'_apply, ArtinSoluble.Z.K.cob_mul, mul_sub, mul_smul_comm, cob_map, List.length_map]
  refine (h.exact (fun r U => if r.length + s.length = g then u r s U + (-1 : ℤ) ^ r.length • cob (w · r U) s else 0) (fun r => ?_) (fun r U t m => ?_) o).imp
    fun v a => ⟨a.1, fun r U l t m => by rw [a.2 r U t m, if_pos l, cob_apply, cob_apply, add_sub_cancel_right]⟩
  · split_ifs; swap; exact .zero
    refine (d r s).add (.smul (fun U V t t' j => ?_) _)
    exact (cob_congr fun s _ l => (q s l).1 r U V t t' j).trans cob_add
  by_cases l : r.length + s.length = g + 1; swap
  · exact (cob_congr fun _ _ _ => if_neg (by omega)).trans cob_zero
  rw [cob_congr fun _ _ _ => if_pos (by omega), cob_add, cob_sign, sub_eq_zero.1 (cl r s U ne l t m),
    cob_congr fun s _ e => (q s e).2 r U (by omega) t m, cob_sub, cob_smul, cob_comm]
  simp [cob_apply]

end ArtinAllFields.SphereSpectrum.PerfectRings.PerfectRingPrimitives
