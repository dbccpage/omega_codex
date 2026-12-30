import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.ConeGeometry.ReductionTheory
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.ConeGeometry.LocalCohomology
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.ConeGeometry.LocallyFiniteChains
noncomputable section
open Filter Topology Set
open ArtinSoluble.Z.K (cob_cons map_cob cob_mem cob_congr cob_cob cob_sub cob_add cob_map cob_nil cob_zero)
open ArtinSoluble.L.Op.FiniteDomination hiding Ch dl ex bd mp sp
namespace ArtinAllFields.SphereSpectrum.PoincareDuality₃.ConeGeometry
open Ch Ch.PD
variable {K V Γ : Type} [Group Γ] [Field K] {N : ℕ} [NormedAddCommGroup V] [NormedSpace ℝ V] {X B P : Set V} {ev : (Fin N → K) → V →ₗ[ℝ] ℝ}
  {Λ : Submodule ℤ (Fin N → K)} {Δ : Subgroup (GeneralLinearOver K N)} {ρ : Representation ℝ Δ V} {Q : V} {b : SubspaceFlagVertex K N → V} {s r : List (SubspaceFlagVertex K N)} {E : CoordSubspace K N}

variable (Γ P) in
@[ext] structure Free where
  g : Γ
  x : P

instance : MulAction Γ (Free Γ P) where
  smul γ j := ⟨γ * j.g, j.x⟩
  one_smul _ := Free.ext (one_mul _) rfl
  mul_smul _ _ _ := Free.ext (mul_assoc _ _ _) rfl

@[simp] theorem Free.smul_g (γ : Γ) (j : Free Γ P) : (γ • j).g = γ * j.g := rfl
@[simp] theorem Free.smul_x (γ : Γ) (j : Free Γ P) : (γ • j).x = j.x := rfl

instance : IsCancelSMul Γ (Free Γ P) := isCancelSMul_iff_eq_one_of_smul_eq.2 fun _ _ h => mul_eq_right.1 (congrArg Free.g h)

instance isCancelSMul_coneSpace : IsCancelSMul Δ (SubspaceFlagVertex K N) := isCancelSMul_iff_eq_one_of_smul_eq.2 fun _ _ h => Subtype.ext (mul_eq_right.1 (congrArg Vx.g h))

variable (ρ) in
def pr (j : Free Δ P) : V := ρ j.g j.x

theorem free_projection_smul (γ : Δ) (j : Free Δ P) : pr ρ (γ • j) = ρ γ (pr ρ j) := by simp [pr]

theorem bd_face (u : r ⊆ s) : (tits K N).bd s → (tits K N).bd r := fun ⟨E, a, b, c⟩ => ⟨E, a, b, fun v m => c v (u m)⟩

def Above (s r : List (SubspaceFlagVertex K N)) : Prop := ∀ E, E ≠ ⊥ ∧ E ≠ ⊤ ∧ Shares s E → ∃ E' ≥ E, E' ≠ ⊤ ∧ Shares r E'

theorem isCar [CharZero K] : IsCar Δ (Above (K := K) (N := N)) := by
  have mv (γ : Δ) {s : List (SubspaceFlagVertex K N)} {E} (h : Shares s E) : Shares (s.map (γ • ·)) (CoordSubspace.move γ.1 E) := List.forall_mem_map.2 fun v m => ⟨E, h v m, rfl⟩
  refine ⟨fun s s' r u k E ⟨a, b, c⟩ => k E ⟨a, b, fun v m => c v (u m)⟩, fun γ s r k E ⟨a, b, c⟩ => ?_, fun s ne n z hz cl => ?_⟩
  · obtain ⟨E', a, b, c⟩ := k (CoordSubspace.move γ⁻¹.1 E) ⟨move_bot.not.2 a, move_top.not.2 b, Ch.PD.inv_mv γ s ▸ mv γ⁻¹ c⟩
    exact ⟨CoordSubspace.move γ.1 E', fun x m => ⟨_, a ⟨x, m, rfl⟩, by simp⟩, move_top.not.2 b, mv γ c⟩
  by_cases b : (tits K N).bd s; swap
  · exact ⟨cone default z, ex_mem hz fun t _ l => delta_mem_span (fun E k => (b ⟨E, k⟩).elim) (by simpa), bd_cone cl⟩
  obtain ⟨E, mx⟩ := exists_maximal_of_wellFoundedGT (fun E : CoordSubspace K N => E ≠ ⊥ ∧ E ≠ ⊤ ∧ Shares s E) b
  have ab {r E'} (l : E ≤ E') (t : E' ≠ ⊤) (sh : Shares r E') : Above s r := fun F k =>
    ⟨E', (((s.head ne).chain.total (k.2.2 _ (s.head_mem ne)) (mx.1.2.2 _ (s.head_mem ne))).elim id (mx.2 k)).trans l, t, sh⟩
  let f (v : SubspaceFlagVertex K N) : SubspaceFlagVertex K N := ⟨v.g, insert E (v.fl ∩ Ici E), (v.chain.mono inter_subset_left).insert fun _ m _ => .inl m.2⟩
  obtain ⟨w, hw, e⟩ := exists_boundary_of_contiguous f hz cl fun t r a u => by
    obtain ⟨E', l, n, sh⟩ := a E mx.1
    exact ab l n fun v m => (u v m).elim (sh v) fun ⟨x, i, e⟩ => e ▸ .inr ⟨sh x i, l⟩
  refine ⟨w + cone (f default) (mp f z), add_mem hw ?_, by rw [map_add, e, bd_cone (by rw [bd_mp, cl, map_zero]), sub_add_cancel]⟩
  rw [mp, map_ex]
  refine ex_mem hz fun t _ l => ?_
  rw [cone_delta, ← List.map_cons]
  exact delta_mem_span (ab le_rfl mx.1.2.1 (List.forall_mem_map.2 fun _ _ => .inl rfl)) (by simpa)

theorem eval_eq_zero_of_mem_hull (hb : IsIdeal ev b) (t : E ≠ ⊤) (sh : Shares s E) (m : Q ∈ hl (s.map b)) (x) (i : x ∈ E) : ev x Q = 0 :=
  hl_subset_of_convex (ev x).ker.convex (List.forall_mem_map.2 fun v m => let ⟨_, _, a, b, _⟩ := hb.ker v; b x (a E (sh v m) t i)) m

variable [CharZero K] [NeZero N] [FiniteDimensional ℝ V]

theorem Ctx.range_free_projection (h : Ctx X ev Λ ρ) : range (pr ρ (P := semi ev Λ)) = semi ev Λ :=
  Subset.antisymm (range_subset_iff.2 fun j => h.semi_act _ j.x.2) fun Q m => ⟨⟨1, Q, m⟩, by simp [pr]⟩

theorem Ctx.forward (h : Ctx X ev Λ ρ) : ∃ (F : List (Free Δ (semi ev Λ)) → List (SubspaceFlagVertex K N) →₀ ℤ) (T : Set (SubspaceFlagVertex K N)) (B : SubspaceFlagVertex K N → Set V),
    IsOp Δ F ∧ T.Finite ∧ (∀ v, IsCompact (B v) ∧ B v ⊆ X) ∧ ∀ s r, F s r ≠ 0 → r ≠ [] → ∃ Q ∈ hl (s.map (pr ρ)),
      (∃ E ∈ flag ev Λ Q, E ≠ ⊥ ∧ E ≠ ⊤ ∧ Shares r E) ∨ (∃ γ : Δ, ∀ v ∈ r, γ • v ∈ T) ∧ ∃ v ∈ r, Q ∈ cn (B v) := by
  obtain ⟨B, u, cp, cov⟩ := h.cover
  obtain ⟨S, op, sm⟩ := exists_sub (Γ := Δ) (pr ρ (P := semi ev Λ)) (by rw [h.range_free_projection]; exact convex_semi) (fun γ => ⟨ρ γ, free_projection_smul γ⟩) (fun _ => True)
    (fun t => (∃ E, E ≠ ⊥ ∧ E ≠ ⊤ ∧ ∀ j ∈ t, E ∈ flag ev Λ (pr ρ j)) ∨ ∃ γ : Δ, ∀ j ∈ t, pr ρ (γ • j) ∈ cn B) (by simp) (by simp)
    (fun γ t => Or.imp (fun ⟨E, a, b, c⟩ => ⟨CoordSubspace.move γ.1 E, move_bot.not.2 a, move_top.not.2 b,
      List.forall_mem_map.2 fun j m => by rw [free_projection_smul, h.flag_act]; exact ⟨E, c j m, rfl⟩⟩) fun ⟨δ, k⟩ => ⟨δ * γ⁻¹, by simpa [mul_smul]⟩)
    fun s _ Q m => by
      obtain ⟨E, a, b, c⟩ | ⟨γ, c⟩ := cov {x | x ∈ s.map (pr ρ)} (List.forall_mem_map.2 fun j _ => h.semi_act _ j.x.2) (List.finite_toSet _) Q m
      exacts [⟨_, c, fun t k => .inl ⟨E, a, b, k⟩⟩, ⟨_, nhdsWithin_le_nhds c, fun t k => .inr ⟨γ, fun j m => by rw [free_projection_smul]; exact k j m⟩⟩]
  obtain ⟨e, ee, eB⟩ : ∃ e : Free Δ (semi ev Λ) → Δ, (∀ (γ : Δ) j, e (γ • j) = γ * e j) ∧ ∀ (γ : Δ) j, pr ρ (γ • j) ∈ cn B → ρ (e j)⁻¹ (pr ρ j) ∈ cn B :=
    ⟨fun j => j.g * (Classical.epsilon fun γ => ρ γ j.x ∈ cn B)⁻¹, fun γ j => mul_assoc _ _ _,
      fun γ j m => by simpa [pr] using Classical.epsilon_spec (p := fun γ => ρ γ j.x ∈ cn B) ⟨_, m⟩⟩
  let ν (j : Free Δ (semi ev Λ)) : SubspaceFlagVertex K N := ⟨e j, flag ev Λ (pr ρ j), flag_chain⟩
  have νe (γ : Δ) (j) : ν (γ • j) = γ • ν j := Vx.ext (congrArg Subtype.val (ee γ j)) ((congrArg _ (free_projection_smul γ j)).trans (h.flag_act γ))
  obtain ⟨g, hg⟩ := (Subtype.val_injective (p := (· ∈ Δ))).hasLeftInverse
  refine ⟨_, ν '' {j | pr ρ j ∈ cn B}, fun v => ρ (g v.g) '' B, (isOp_map νe).comp op, ?_,
    fun v => ⟨cp.image (ρ _).continuous_of_finiteDimensional, image_subset_iff.2 fun Q m => h.stable _ Q (u m)⟩, fun s r n ne => ?_⟩
  · obtain ⟨T, a, b⟩ := h.polytope cp u
    refine (Finite.preimage (f := fun v : SubspaceFlagVertex K N => (v.g⁻¹, v.fl)) (fun v _ w _ k => by simpa [Vx.ext_iff] using k)
      (((h.finite T.finite_toSet (((subset_convexHull ℝ _).trans b).trans h.le_semi) cp u).image Subtype.val).prod (h.flags cp u))).subset ?_
    rintro _ ⟨j, m, rfl⟩
    refine ⟨⟨(e j)⁻¹, ?_, rfl⟩, _, m, rfl⟩
    obtain ⟨d, d0, w, i, k⟩ := eB 1 j (by rwa [one_smul])
    obtain ⟨c, c0, y, m, l⟩ := m
    have : c ≠ 0 := left_ne_zero_of_smul (l.trans_ne (ne_of_mem_of_not_mem (h.semi_act _ j.x.2) (zero_notMem h.lat)))
    exact ⟨y, interior_subset (a m), c⁻¹ * d, by positivity, w, i, by rw [mul_smul, k, ← l, map_smul, inv_smul_smul₀ this]⟩
  obtain ⟨t, n, rfl⟩ := mp_ne n
  have ne : t ≠ [] := by simpa using ne
  obtain ⟨j, m⟩ := t.exists_mem_of_ne_nil ne
  have sm := sm s t ‹_›
  refine ⟨_, sm.1 j m, (sm.2 trivial ne).imp (fun ⟨E, a, b, c⟩ => ⟨E, c j m, a, b, List.forall_mem_map.2 c⟩) fun ⟨γ, k⟩ =>
    ⟨⟨γ, List.forall_mem_map.2 fun j m => ⟨_, k j m, νe γ j⟩⟩, _, List.mem_map_of_mem m, ?_⟩⟩
  obtain ⟨c, c0, y, i, l⟩ := eB γ j (k j m)
  exact ⟨c, c0, _, ⟨y, i, rfl⟩, by rw [← map_smul, l, show g (ν j).g = e j from hg _, ρ.self_inv_apply]⟩

theorem Ctx.mem_semi (h : Ctx X ev Λ ρ) (hb : IsIdeal ev b) (v) : b v ∈ semi ev Λ := by
  obtain ⟨E, t, -, -, k⟩ := hb.ker v
  obtain ⟨c, p, k⟩ := k Λ h.lat.fg
  exact ⟨hb.nonneg v, _, half_pos p, ne_top_of_le_ne_top t (Submodule.span_le.2 fun x m => by_contra fun n => by linarith [k x m.1 n, m.2])⟩

theorem Ctx.finite_cuts (h : Ctx X ev Λ ρ) (hb : IsIdeal ev b) (be : ∀ (γ : Δ) v, b (γ • v) = ρ γ (b v)) (cp : IsCompact B) (u : B ⊆ X) (s : List (SubspaceFlagVertex K N)) :
    {γ : Δ | Cuts B ((s.map (γ • ·)).map b)}.Finite :=
  (h.finite (s.map b).finite_toSet (List.forall_mem_map.2 fun v _ => h.mem_semi hb v) cp u).subset fun γ ⟨Q, m, c⟩ => by
    obtain ⟨y, i, rfl⟩ := hl_subset_of_convex (K := ρ γ '' hl (s.map b)) ((convex_convexHull _ _).linear_image _)
      (List.forall_mem_map.2 (List.forall_mem_map.2 fun v m => ⟨_, mem_hull_of_mem₂ (List.mem_map_of_mem m), (be γ v).symm⟩)) m
    exact ⟨y, i, c⟩

theorem Ctx.bounds (h : Ctx X ev Λ ρ) (hb : IsIdeal ev b) (be : ∀ (γ : Δ) v, b (γ • v) = ρ γ (b v))
    (cell : ∀ B ⊆ X, ∀ s : List (SubspaceFlagVertex K N), Cuts B (s.map b) → s ≠ [] ∧ ¬ (tits K N).bd s) {k M : Type} [Field k] [AddCommGroup M] [Module k M]
    {θ : List V → k} (th : IsThom θ) {p} (pX : p ∈ X) (n : ℕ) {z : List (SubspaceFlagVertex K N) → M} (cof : Cof Δ z) (cl : ∀ t, t ≠ [] → ¬ (tits K N).bd t → bdry z t = 0)
    (deg : ∑ᶠ s : List (SubspaceFlagVertex K N), θ (-p :: s.map b) • z s = 0) : ∃ w, Cof Δ w ∧ ∀ t, t.length = n + 1 → ¬ (tits K N).bd t → bdry w t = z t := by
  obtain ⟨F, T, B, op, fT, hB, sm⟩ := h.forward
  obtain ⟨ι, ιe, ιb⟩ : ∃ ι : SubspaceFlagVertex K N → Free Δ (semi ev Λ), (∀ (γ : Δ) v, ι (γ • v) = γ • ι v) ∧ ∀ s : List (SubspaceFlagVertex K N), (s.map ι).map (pr ρ) = s.map b := by
    obtain ⟨g, hg⟩ := gauge Δ (SubspaceFlagVertex K N)
    exact ⟨fun v => ⟨g v, _, h.mem_semi hb ((g v)⁻¹ • v)⟩, fun γ v => Free.ext (hg γ v) (by simp [hg, mul_smul]), fun s => by simp [pr, be]⟩
  have op' : IsOp Δ fun s : List (SubspaceFlagVertex K N) => F (s.map ι) := by simpa only [extend_delta] using op.comp (isOp_map ιe)
  obtain ⟨H, He, H0, Hb, Hc⟩ := isCar.exists_htpy (fun s E k => ⟨E, le_rfl, k.2⟩) op' fun s r n E k => by
    obtain rfl | ne := eq_or_ne r []
    · exact ⟨E, le_rfl, k.2.1, by simp [Shares]⟩
    obtain ⟨Q, m, ⟨_, ⟨a, a0, rfl⟩, -, c⟩ | ⟨-, v, -, c⟩⟩ := ιb s ▸ sm _ r n ne
    exacts [⟨_, ker_le h.lat (eval_eq_zero_of_mem_hull hb k.2.1 k.2.2 m) a0, c⟩, ((cell _ (hB v).2 s ⟨Q, m, c⟩).2 ⟨E, k⟩).elim]
  have := fT.to_subtype
  refine (solve (k := k) {t | t.length = n + 1 ∧ ¬ (tits K N).bd t} {u | u.length = n + 2 ∧ ∃ γ : Δ, ∀ v ∈ u, γ • v ∈ T} (by simp)
    ⟨((List.finite_length_eq T (n + 2)).image (List.map Subtype.val)).toFinset, fun u ⟨l, γ, i⟩ =>
      ⟨γ, (Finite.mem_toFinset _).2 ⟨u.pmap (fun v m => ⟨γ • v, m⟩) i, by simpa, by simp [List.map_pmap]⟩⟩⟩ cof op'.eqv fun η su co => ?_).elim
    fun w ⟨cw, e⟩ => ⟨_, cw.add (cof.push He), fun t l nb => ?_⟩
  swap
  · have ne := List.ne_nil_of_length_eq_add_one l
    have : push H (bdry z) t = 0 := pair_eq_zero fun s a => by_contra fun n => a (cl s (by rintro rfl; simp [H0] at n) fun ⟨E, k⟩ =>
      let ⟨E', l, c⟩ := Hc s t n E k; nb ⟨E', ne_bot_of_le_ne_bot k.1 l, c⟩)
    rw [cw.bdry_add (cof.push He) ne, e t ⟨l, nb⟩, cof.bdry_htpy equivariant_kroneckerDelta op'.eqv He Hb ne, this, push_kroneckerDelta]; abel
  obtain ⟨C, i, u⟩ := h.polytope ((η.support.isCompact_biUnion fun r _ => r.finite_toSet.isCompact_biUnion fun v _ => (hB v).1).insert p)
    (insert_subset pX (iUnion₂_subset fun _ _ => iUnion₂_subset fun v _ => (hB v).2))
  replace i := i.trans interior_subset
  simp only [insert_subset_iff, iUnion_subset_iff] at i
  have cp := C.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨c, β, cut, e⟩ := local_gen th (pr ρ (P := semi ev Λ)) (by rw [h.range_free_projection]; exact convex_semi) (by rw [h.range_free_projection]; exact zero_notMem h.lat) cp
    (convex_convexHull _ _) (fun m => zero_notMem h.lat (h.le_semi (u m))) i.1
    (fun x m n => by rw [h.range_free_projection]; exact mem_of_superset (h.isOpen.mem_nhds (h.mem_of_mem_cone_of_ne_zero u m n)) h.le_semi) (α := fun s => ex η (F s))
    (fun s => by_contra fun n => by
      rw [← map_cob (ex η), ← op.bd, ex_bd] at n
      obtain ⟨r, a, n⟩ := ex_ne n
      obtain ⟨t, sub, l, m⟩ := cob_ne n
      obtain ⟨Q, -, ⟨E, -, c⟩ | ⟨c, -⟩⟩ := sm s r a (List.ne_nil_of_length_eq_add_one l.symm)
      exacts [(su t m).2 (bd_face sub ⟨E, c⟩), n (co r ⟨by rw [← l, (su t m).1], c⟩)])
    fun s n => by
      obtain ⟨r, a, n⟩ := ex_ne n
      obtain ⟨Q, m, ⟨E, -, c⟩ | ⟨-, v, j, c⟩⟩ := sm s r a (List.ne_nil_of_length_eq_add_one (su r n).1)
      exacts [((su r n).2 ⟨E, c⟩).elim, ⟨Q, m, cone_mono₂ (i.2 r (Finsupp.mem_support_iff.2 n) v j) c⟩]
  have fin {η : List (SubspaceFlagVertex K N) → k} (c : ∀ s, η s ≠ 0 → Cuts (convexHull ℝ (C : Set V)) (s.map b)) : LocallyFiniteChainPairing Δ η :=
    fun s => (h.finite_cuts hb be cp u s).subset fun _ n => c _ n
  simp only [e, ιb, cob_map]
  rw [LocallyFiniteChainPairing.stokes (η := fun s => θ (-p :: s.map b)) (β := fun s => β (s.map ι)) (fin fun s n => ?_) (fin fun s n => ιb s ▸ cut _ n) cof
    fun s n => (cell _ u s (ιb s ▸ cut _ n)).elim (cl s), deg, smul_zero]
  exact .tail (convex_convexHull _ _) (fun m => zero_notMem h.lat (h.le_semi (u m))) i.1 ⟨0, th.hit _ n, 0, le_rfl, p, i.1, zero_smul _ _⟩

theorem exists_representation_equivariant [MulAction (GeneralLinearOver K N) X] {q} (h : IsForms X ev q) (hb : IsIdeal ev b) (neat : IsNeat Δ) (lat : IsLat Δ Λ)
    (fin : ∀ Q ∈ X, ∀ R, {x | x ∈ Λ ∧ ev x Q ≤ R}.Finite) : ∃ ρ : Representation ℝ Δ V, Ctx X ev Λ ρ ∧ ∀ (γ : Δ) v, b (γ • v) = ρ γ (b v) := by
  choose A hA using h.lin
  have top := (Submodule.span ℝ X).eq_top_of_nonempty_interior' ⟨_, interior_maximal Submodule.subset_span h.isOpen (h.q_bot 1)⟩
  have act (γ : GeneralLinearOver K N) (x Q) : ev (γ.val.mulVec x) (A γ Q) = ev x Q :=
    LinearMap.congr_fun (LinearMap.ext_on (f := ev (γ.val.mulVec x) ∘ₗ (A γ).toLinearMap) top fun Q m => by simpa [hA] using h.ev_smul γ x ⟨Q, m⟩) Q
  have uniq (γ : GeneralLinearOver K N) {Q Q'} (e : ∀ x, ev (γ.val.mulVec x) Q' = ev x Q) : A γ Q = Q' := h.ext _ _ fun x => by
    simpa using (act γ (γ⁻¹.val.mulVec x) Q).trans (e _).symm
  refine ⟨⟨⟨fun γ => (A γ).toLinearMap, LinearMap.ext fun Q => uniq _ (by simp)⟩, fun γ δ => LinearMap.ext fun Q => uniq _ fun x => by
    simp [← Matrix.mulVec_mulVec, act]⟩, ⟨lat, h.isOpen, h.convex, ⟨_, h.q_bot 1⟩, fun γ Q m => mem_of_eq_of_mem (hA γ ⟨Q, m⟩).symm (Subtype.mem _), fun γ => act γ,
    fun Q m x => h.nonneg x ⟨Q, m⟩, h.add_mem, fin, fun Q m => ?_, fun R => ?_⟩, fun γ v => (uniq γ (hb.smul γ v)).symm⟩
  · obtain ⟨ε, p, R, k⟩ := h.bdd Δ Λ lat {⟨Q, m⟩} isCompact_singleton
    exact ⟨ε, p, (k _ rfl).1⟩
  obtain ⟨B, cp, k⟩ := h.mahler Δ Λ neat lat ⊤ R 1 one_pos
  exact ⟨_, Subtype.coe_image_subset _ B, cp.image continuous_subtype_val, fun Q m a b => let ⟨γ, i, j⟩ := k ⟨Q, m⟩ R a b b; ⟨⟨γ, i.1⟩, _, j, hA _ _⟩⟩

end ArtinAllFields.SphereSpectrum.PoincareDuality₃.ConeGeometry
