import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.LinearSphere
noncomputable section
open scoped Classical
open Module Function
namespace ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
open Ch
open ArtinSoluble.Z.K (cob_cons map_cob cob_mem cob_congr cob_cob cob_sub cob_add cob_neg cob_map cob_nil cob_mul prism map_prism cob_prism prism_mem)
open ArtinSoluble.L.Op.FiniteDomination (dl ex extend_delta ex_sub map_ex mp)
variable {I J M W ι k Γ Δ : Type} [AddCommGroup M] [AddCommGroup W] [Module ℝ W] [Field k] [Group Γ] [Group Δ] {n : ℕ}

structure IsThom (θ : List W → k) : Prop where
  supp : Kills (miss {0}) θ
  closed : cob θ = 0
  len : ∀ s, s.length ≠ finrank ℝ W + 1 → θ s = 0
  ne : ∀ b, Kills (miss {0}) b → cob b ≠ θ

theorem exists_cube [Fintype ι] (b : Basis ι ℝ W) :
    ∃ x, (∀ i, b.repr x i = -1 / 2) ∧ Gen (miss {0}) (finrank ℝ W) (cube b x Finset.univ.toList) := by
  have hx i : b.repr (b.equivFun.symm fun _ => -1 / 2) i = -1 / 2 := congrFun (b.equivFun.apply_symm_apply _) i
  have := gen_cube b hx Finset.univ.nodup_toList
  rw [flat_eq b (by simp), Finset.length_toList, Finset.card_univ, ← finrank_eq_card_basis b] at this
  exact ⟨_, hx, this⟩

variable {θ : List W → k}

theorem IsThom.ex_ne (h : IsThom θ) {Q} (g : Gen (miss {0}) n Q) : ex θ Q ≠ 0 := fun z =>
  let ⟨b, b1, b2⟩ := g.exact h.supp h.closed z; h.ne b b1 b2

variable (W k) in
theorem exists_thom [FiniteDimensional ℝ W] : ∃ θ : List W → k, IsThom θ := by
  obtain ⟨x, -, g⟩ := exists_cube (finBasis ℝ W)
  obtain ⟨θ, t1, t2, t3, t4⟩ := g.dual
  refine ⟨fun s => Algebra.linearMap ℤ k (θ s), fun s m => by simp [t1 s m], funext fun s => by rw [← map_cob]; simp [t2],
    fun s l => by simp [t3 s l], fun b m e => ?_⟩
  have := g.cyc m
  rw [e, ← map_ex, t4] at this; simp at this

theorem IsThom.simplex (h : IsThom θ) (b : Basis (Fin n) ℝ W) {x} (hx : ∀ i, b.repr x i < 0) : θ (.ofFn b ++ [x]) ≠ 0 := by
  have := gen_simplex b hx (List.nodup_finRange n)
  rw [flat_eq b (by simp)] at this
  simpa [List.ofFn_eq_map] using h.ex_ne this

theorem IsThom.gen [FiniteDimensional ℝ W] [Module k M] (h : IsThom θ) {π : I → W} (su : Surjective π) {c : List I → M}
    (s : Kills (List.map π ⁻¹' miss {0}) c) (cl : cob c = 0) :
    ∃ m b, Kills (List.map π ⁻¹' miss {0}) b ∧ ∀ s, c s = θ (s.map π) • m + cob b s := by
  obtain ⟨x, -, g⟩ := exists_cube (finBasis ℝ W)
  generalize cube (finBasis ℝ W) x _ = Q at g
  choose σ hσ using su
  let m := (ex θ Q)⁻¹ • ex (fun s => c (s.map σ)) Q
  let f := (LinearMap.toSpanSingleton k M m).restrictScalars ℤ
  obtain ⟨b, b1, b2⟩ := g.exact (c := fun s => c (s.map σ) - f (θ s))
    (fun t m => by simpa [h.supp t m] using s _ (by simpa [comp_def, hσ]))
    (funext fun t => by rw [cob_sub, ← map_cob, ← cob_map]; simp [cl, h.closed]) (by rw [ex_sub, ← map_ex]; simp [f, m, h.ex_ne g])
  refine ⟨m, fun t => b (t.map π) + prism (σ ∘ π) id c t, fun t mt => ?_, fun t => ?_⟩
  · simp only [b1 _ mt, zero_add]
    refine prism_mem (S := (⊥ : AddSubgroup M)) fun r hr _ => s r (miss_anti (List.forall_mem_map.2 fun v m => ?_) mt)
    obtain ⟨w, mw, e | e⟩ := hr v m <;> simpa only [e, comp, hσ, id] using List.mem_map_of_mem mw
  · have : prism (σ ∘ π) id (cob c) t = 0 := prism_mem (S := (⊥ : AddSubgroup M)) fun r _ _ => congrFun cl r
    rw [cob_add, ← cob_map, b2, cob_prism, this]; simp [f]

theorem IsThom.isTrace [FiniteDimensional ℝ W] [Subsingleton Δ] (h : IsThom θ) {π : I → W} (su : Surjective π) {Φ : Sys k Δ I k} (v : Φ.Valid)
    (sub : ∀ s a, a ∈ Φ.sub s) (null : ∀ s a, a ∈ Φ.null s ↔ s.map π ∈ miss {0} ∨ a = 0) :
    Φ.IsTrace (finrank ℝ W) (fun s a => a * θ (s.map π)) ⊤ := by
  have co : ∀ {M : Type} [AddCommGroup M] [Module k M] {c : List I → M}, Kills (List.map π ⁻¹' miss {0}) c → Φ.IsCo fun s a => a • c s :=
    fun m => ⟨fun a => by simp [m [] (by simp)], fun s => ⟨by simp [add_smul], by simp [mul_smul]⟩,
      fun s a _ z => ((null s a).1 z).elim (fun z => by simp [m s z]) fun z => by simp [z],
      fun γ s a _ _ => by rw [Subsingleton.elim γ 1, v.list_one, v.ρ_one]⟩
  have c1 : Φ.IsCo fun s a => a * θ (s.map π) := co fun s m => h.supp _ m
  have k1 : Kills (List.map π ⁻¹' miss {0}) (Φ.of · 1) := fun s m => Sys.of_null ((null _ _).2 (.inl m))
  refine ⟨c1, fun s l a _ => by simp [h.len (s.map π) (by simpa)], by simp, fun s a _ => by simp [cob_mul, ← cob_map, h.closed],
    fun x cl z => ?_, fun a _ => ?_⟩
  · let q := (LinearMap.range Φ.D).mkQ
    obtain ⟨m, b, b1, b2⟩ := h.gen su (c := fun s => q (Φ.of s 1)) (fun s m => (congrArg q (k1 s m)).trans (map_zero q))
      (funext fun s => by rw [← map_cob, ← v.d_of (sub _ _)]; simp [q])
    have : q = (Φ.desc fun s a => a * θ (s.map π)).smulRight m + (Φ.desc fun s a => a • b s) ∘ₗ Φ.D := Sys.hom_ext fun s _ a ha => by
      have := (Φ.isCo_of.lin s).smul a 1 (sub _ _)
      rw [smul_eq_mul, mul_one] at this
      conv_lhs => rw [this, map_smul, b2]
      simp [c1.desc_of ha, (co b1).desc_d v ha, ArtinSoluble.Z.K.cob_smul, mul_smul]
    simpa [q, cl, z] using LinearMap.congr_fun this x
  · obtain ⟨x, -, g⟩ := exists_cube (finBasis ℝ W)
    generalize cube (finBasis ℝ W) x _ = Q at g
    choose σ hσ using su
    refine ⟨(a / ex θ Q) • ex (fun s => Φ.of (s.map σ) 1) Q, ?_, ?_⟩
    · rw [Sys.d_smul, ← Sys.D_apply, ← LinearMap.restrictScalars_apply ℤ Φ.D, map_ex]
      simp only [LinearMap.restrictScalars_apply, Sys.D_apply, v.d_of (sub _ _), cob_map]
      rw [g.cyc fun s m => k1 _ (by simpa [comp_def, hσ]), smul_zero]
    · rw [map_smul, ← LinearMap.restrictScalars_apply ℤ (Φ.desc _), map_ex]
      simp [c1.desc_of (sub _ _), comp_def, hσ, h.ex_ne g]

theorem IsThom.ne_prod {W' : Type} [AddCommGroup W'] [Module ℝ W'] [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'] {θ c : List (W × W') → k}
    (h : IsThom θ) (k1 : Kills (List.map Prod.fst ⁻¹' miss {0}) c) (k2 : Kills (List.map Prod.snd ⁻¹' miss {0}) c) : cob c ≠ θ := by
  rintro rfl
  obtain ⟨x, hx, g⟩ := exists_cube ((finBasis ℝ W).prod (finBasis ℝ W'))
  refine h.ex_ne g (cube_bd _ hx (Finset.nodup_toList _) (k1 _ (by simp)) ?_)
  rintro s (i | i) - t ne hs
  · exact k1 _ (mem_miss (convex_hyperplane ((finBasis ℝ W).coord i).isLinear t) (List.forall_mem_map.2 hs)
      (by rintro _ e rfl; exact ne (by simpa using e.symm)))
  · exact k2 _ (mem_miss (convex_hyperplane ((finBasis ℝ W').coord i).isLinear t) (List.forall_mem_map.2 hs)
      (by rintro _ e rfl; exact ne (by simpa using e.symm)))

theorem IsThom.ne_periodic [Fintype ι] (h : IsThom θ) (b : Basis ι ℝ W) {c : List W → k} (nil : c [] = 0)
    (per : ∀ i s, c (List.map (· + b i) s) = c s) :
    ∃ s, (∀ a ∈ Submodule.span ℤ (Set.range b), a ≠ 0 → List.map (· + a) s ∈ miss {0}) ∧ cob c s ≠ θ s := by
  by_contra! e
  obtain ⟨x, hx, g⟩ := exists_cube b
  refine h.ex_ne g (Eq.trans (Eq.symm ?_) (cube_periodic b x Finset.univ.toList nil per))
  rw [← sub_eq_zero, ← ex_sub]
  refine cube_supp b hx (Finset.nodup_toList _) fun s hs => sub_eq_zero.2 (e s fun a m ne => ?_)
  obtain ⟨i, hi⟩ : ∃ i, b.repr a i ≠ 0 := by simpa [b.ext_elem_iff (x := a)] using ne
  obtain ⟨z, hz⟩ := (b.mem_span_iff_repr_mem ℤ a).1 m i
  refine mem_miss ((convex_Ioo (z - 1 : ℝ) (z + 1)).linear_preimage (b.coord i)) (List.forall_mem_map.2 fun v m => ?_) ?_
  · obtain e | ⟨-, e⟩ := hs v m i <;> constructor <;> simp only [b.coord_apply, map_add, Finsupp.add_apply, ← hz, eq_intCast] <;> linarith
  · rintro _ ⟨l1, l2⟩ rfl
    rw [map_zero] at l1 l2; norm_cast at l1 l2
    exact hi (by simp [← hz]; omega)

variable (k) in
@[simps act ρ sub] def linSys (act : Γ → I → I) (π : I → W) : Sys k Γ I k :=
  ⟨act, fun _ a => a, fun _ => ⊤, fun s => if s.map π ∈ miss {0} then ⊤ else ⊥⟩

@[simp] theorem mem_linSys {act : Γ → I → I} {π : I → W} {s} {a : k} : a ∈ (linSys k act π).null s ↔ s.map π ∈ miss {0} ∨ a = 0 := by
  dsimp only [linSys]
  split_ifs with h
  exacts [iff_of_true trivial (.inl h), (or_iff_right h).symm]

variable (k) in
abbrev sphSys (r : Representation ℝ Γ W) : Sys k Γ (Γ × W) k := linSys k (fun γ v => (γ * v.1, r γ v.2)) Prod.snd

theorem map_miss_zero {W' : Type} [AddCommGroup W'] [Module ℝ W'] (f : W →ₗ[ℝ] W') (inj : Injective f) {s : List W} :
    s.map f ∈ miss {0} ↔ s ∈ miss {0} := by
  rw [map_mem_miss, show f ⁻¹' {0} = {0} from Set.ext fun _ => map_eq_zero_iff f inj]

theorem sphSys_valid (r : Representation ℝ Γ W) : (sphSys k r).Valid where
  act_one := by simp
  act_mul := by simp [mul_assoc]
  free γ i h := by simpa using congrArg Prod.fst h
  lin _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  ρ_one _ := rfl
  ρ_mul _ _ _ := rfl
  sub_anti _ _ _ _ := le_rfl
  null_anti _ _ _ l _ m := mem_linSys.2 ((mem_linSys.1 m).imp_left (miss_anti (List.map_subset _ l)))
  sub_act := by simp
  null_act γ _ _ m := mem_linSys.2 ((mem_linSys.1 m).imp_left fun m => by
    simpa [comp_def] using (map_miss_zero (r γ) (r.apply_bijective γ).1).2 m)

end ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
