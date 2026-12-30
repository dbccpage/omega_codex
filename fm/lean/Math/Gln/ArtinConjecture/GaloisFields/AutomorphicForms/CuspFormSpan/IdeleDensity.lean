import Mathlib
import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.SUnitCharacters
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology RestrictedProduct
open scoped Classical RestrictedProduct
noncomputable section
namespace ArtinGaloisProofs.F8B_cen
variable {F : Type} [Field F] [NumberField F]

def evF (w : RamanujanSelberg.Pl F) : RamanujanSelberg.Ad F →* w.adicCompletion F where
  toFun x := x.2 w
  map_one' := rfl
  map_mul' _ _ := rfl

def evI (v : InfinitePlace F) : RamanujanSelberg.Ad F →* v.Completion where
  toFun x := x.1 v
  map_one' := rfl
  map_mul' _ _ := rfl

theorem ad_ext {x y : RamanujanSelberg.Ad F} (h : ∀ w, evF w x = evF w y) (h' : ∀ v, evI v x = evI v y) : x = y :=
  Prod.ext (funext h') (DFunLike.ext _ _ h)

def truncateAdele (A : Set (RamanujanSelberg.Pl F)) (b : Bool) : RamanujanSelberg.Ad F →* RamanujanSelberg.Ad F where
  toFun x := (if b then x.1 else 1, ⟨fun w => if w ∈ A then x.2 w else 1, x.2.2.mono fun w hw => by
    show (if w ∈ A then x.2 w else 1) ∈ w.adicCompletionIntegers F
    split_ifs
    · exact hw
    · exact one_mem _⟩)
  map_one' := ad_ext (fun w => by show (if w ∈ A then (1 : w.adicCompletion F) else 1) = 1; simp)
    (fun v => by cases b <;> rfl)
  map_mul' x y := ad_ext (fun w => by
      show (if w ∈ A then x.2 w * y.2 w else 1) = (if w ∈ A then x.2 w else 1) * (if w ∈ A then y.2 w else 1)
      split_ifs <;> simp)
    (fun v => by
      cases b
      · exact (one_mul _).symm
      · rfl)

theorem evalFinite_truncateAdele (A : Set (RamanujanSelberg.Pl F)) (b : Bool) (x : RamanujanSelberg.Ad F) (w : RamanujanSelberg.Pl F) :
    evF w (truncateAdele A b x) = if w ∈ A then evF w x else 1 := rfl

theorem evalInfinite_truncateAdele (A : Set (RamanujanSelberg.Pl F)) (b : Bool) (x : RamanujanSelberg.Ad F) (v : InfinitePlace F) :
    evI v (truncateAdele A b x) = if b then evI v x else 1 := by cases b <;> rfl

def cut (A : Set (RamanujanSelberg.Pl F)) (b : Bool) : (RamanujanSelberg.Ad F)ˣ →* (RamanujanSelberg.Ad F)ˣ := Units.map (truncateAdele A b)

def localToAdele (v : RamanujanSelberg.Pl F) : v.adicCompletion F →* RamanujanSelberg.Ad F where
  toFun x := (1, RestrictedProduct.mulSingle (fun w : RamanujanSelberg.Pl F => w.adicCompletionIntegers F) v x)
  map_one' := Prod.ext rfl (RestrictedProduct.mulSingle_one _ _)
  map_mul' x y := Prod.ext (one_mul _).symm (RestrictedProduct.mulSingle_mul _ _ x y)

def loc (v : RamanujanSelberg.Pl F) : (v.adicCompletion F)ˣ →* (RamanujanSelberg.Ad F)ˣ := Units.map (localToAdele v)

theorem evalFinite_localToAdele (w u : RamanujanSelberg.Pl F) (x : w.adicCompletion F) : evF u (localToAdele w x) =
    RestrictedProduct.mulSingle (fun u : RamanujanSelberg.Pl F => u.adicCompletionIntegers F) w x u := rfl

theorem evalFinite_inv (z : (RamanujanSelberg.Ad F)ˣ) (w : RamanujanSelberg.Pl F) : evF w (↑z⁻¹) = (evF w (z : RamanujanSelberg.Ad F))⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])

theorem evalInfinite_inv (z : (RamanujanSelberg.Ad F)ˣ) (v : InfinitePlace F) : evI v (↑z⁻¹) = (evI v (z : RamanujanSelberg.Ad F))⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])

theorem evalFinite_ne_zero (z : (RamanujanSelberg.Ad F)ˣ) (w : RamanujanSelberg.Pl F) : evF w (z : RamanujanSelberg.Ad F) ≠ 0 := (z.isUnit.map (evF w)).ne_zero

theorem evalInfinite_ne_zero (z : (RamanujanSelberg.Ad F)ˣ) (v : InfinitePlace F) : evI v (z : RamanujanSelberg.Ad F) ≠ 0 := (z.isUnit.map (evI v)).ne_zero

theorem finiteAdele_tendsto_of_componentwise {α : Type} {l : Filter α} {f : α → FiniteAdeleRing (𝓞 F) F} {y : FiniteAdeleRing (𝓞 F) F}
    {T : Set (RamanujanSelberg.Pl F)} (hT : T.Finite) (h : ∀ᶠ k in l, ∀ w, w ∉ T → f k w ∈ w.adicCompletionIntegers F)
    (hy : ∀ w, w ∉ T → y w ∈ w.adicCompletionIntegers F) (t : ∀ w, Tendsto (fun k => f k w) l (𝓝 (y w))) :
    Tendsto f l (𝓝 y) := by
  have hle : (cofinite : Filter (RamanujanSelberg.Pl F)) ≤ 𝓟 Tᶜ := le_principal_iff.2 hT.compl_mem_cofinite
  let y' : Πʳ w : RamanujanSelberg.Pl F, [w.adicCompletion F, (w.adicCompletionIntegers F : Set (w.adicCompletion F))]_[𝓟 Tᶜ] :=
    RestrictedProduct.mk (fun w => y w) (Filter.eventually_principal.2 hy)
  let f' : α → Πʳ w : RamanujanSelberg.Pl F, [w.adicCompletion F, (w.adicCompletionIntegers F : Set (w.adicCompletion F))]_[𝓟 Tᶜ] :=
    fun k => if hk : ∀ w, w ∉ T → f k w ∈ w.adicCompletionIntegers F then
      RestrictedProduct.mk (fun w => f k w) (Filter.eventually_principal.2 hk) else y'
  have t' : Tendsto f' l (𝓝 y') := by
    rw [RestrictedProduct.isEmbedding_coe_of_principal.tendsto_nhds_iff, tendsto_pi_nhds]
    intro w
    refine (t w).congr' (h.mono fun k hk => ?_)
    dsimp only [Function.comp_apply, f']
    rw [dif_pos]
    · rfl
    · exact hk
  refine (((RestrictedProduct.continuous_inclusion hle).tendsto y').comp t').congr' (h.mono fun k hk => ?_)
  dsimp only [Function.comp_apply, f']
  rw [dif_pos]
  · rfl
  · exact hk

theorem tendsto_idele {α : Type} {l : Filter α} {u : α → (RamanujanSelberg.Ad F)ˣ} {z : (RamanujanSelberg.Ad F)ˣ}
    {T : Set (RamanujanSelberg.Pl F)} (hT : T.Finite)
    (h : ∀ᶠ k in l, ∀ w, w ∉ T → evF w (u k : RamanujanSelberg.Ad F) ∈ w.adicCompletionIntegers F ∧
      evF w (↑(u k)⁻¹) ∈ w.adicCompletionIntegers F)
    (hz : ∀ w, w ∉ T → evF w (z : RamanujanSelberg.Ad F) ∈ w.adicCompletionIntegers F ∧ evF w (↑z⁻¹) ∈ w.adicCompletionIntegers F)
    (tF : ∀ w, Tendsto (fun k => evF w (u k : RamanujanSelberg.Ad F)) l (𝓝 (evF w (z : RamanujanSelberg.Ad F))))
    (tI : ∀ v, Tendsto (fun k => evI v (u k : RamanujanSelberg.Ad F)) l (𝓝 (evI v (z : RamanujanSelberg.Ad F)))) :
    Tendsto u l (𝓝 z) := by
  rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
  refine Tendsto.prodMk_nhds ?_ ((MulOpposite.continuous_op.tendsto _).comp ?_)
  · refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 tI) (finiteAdele_tendsto_of_componentwise hT ?_ (fun w hw => (hz w hw).1) tF)
    exact h.mono fun k hk w hw => (hk w hw).1
  · refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun v => ?_) (finiteAdele_tendsto_of_componentwise hT ?_ (fun w hw => (hz w hw).2) fun w => ?_)
    · show Tendsto (fun k => evI v (↑(u k)⁻¹)) l (𝓝 (evI v (↑z⁻¹)))
      simp only [evalInfinite_inv]
      exact (tI v).inv₀ (evalInfinite_ne_zero z v)
    · exact h.mono fun k hk w hw => (hk w hw).2
    · show Tendsto (fun k => evF w (↑(u k)⁻¹)) l (𝓝 (evF w (↑z⁻¹)))
      simp only [evalFinite_inv]
      exact (tF w).inv₀ (evalFinite_ne_zero z w)

theorem norm_inf_natCast (v : InfinitePlace F) (N : ℕ) : ‖(N : v.Completion)‖ = N := by
  have h := (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _) (N : v.Completion)
  rw [map_natCast, Complex.norm_natCast] at h
  exact h.symm

theorem tendsto_e_zero {L : Type} [NormedField L] {x : L} (h : 1 < ‖x‖) :
    Tendsto (fun k : ℕ => (x ^ k + 1)⁻¹) atTop (𝓝 0) := by
  have hx : x ≠ 0 := fun e => by rw [e, norm_zero] at h; linarith
  have t := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := x⁻¹) (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h)
  have t2 := t.mul ((t.const_add 1).inv₀ (by simp))
  rw [zero_mul] at t2
  refine t2.congr fun k => ?_
  have : x ^ k ≠ 0 := pow_ne_zero _ hx
  rw [inv_pow, ← mul_inv]
  congr 1
  field_simp

theorem dense_fin (S : Finset (RamanujanSelberg.Pl F)) :
    DenseRange fun (a : F) (v : S) => algebraMap F (v.1.adicCompletion F) a := by
  refine Metric.denseRange_iff.2 fun x r hr => ?_
  obtain ⟨ζ, -, hζ⟩ := CellEstimates.exists_sInteger_div_approx_completions (S := S) (D := 1)
    ⟨one_ne_zero, fun v _ h => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)⟩ x (half_pos hr)
  refine ⟨(ζ : F), (dist_pi_lt_iff hr).2 fun v => ?_⟩
  have := hζ v
  rw [show ((1 : 𝓞 F) : F) = 1 from map_one _, div_one] at this
  rw [dist_comm, dist_eq_norm]
  exact this.trans_lt (half_lt_self hr)

theorem dense_all (S : Finset (RamanujanSelberg.Pl F)) :
    DenseRange fun a : F => (algebraMap F (InfiniteAdeleRing F) a, fun v : S => algebraMap F (v.1.adicCompletion F) a) := by
  let N : ℕ := 2 * ∏ v ∈ S, Ideal.absNorm v.asIdeal
  have hN : 2 ≤ N := Nat.le_mul_of_pos_right _ (Finset.prod_pos fun v _ =>
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot))
  let e : ℕ → F := fun k => ((N : F) ^ k + 1)⁻¹
  have eI : ∀ v : InfinitePlace F, Tendsto (fun k => algebraMap F (InfiniteAdeleRing F) (e k) v) atTop (𝓝 0) := by
    intro v
    have h : 1 < ‖(N : v.Completion)‖ := by rw [norm_inf_natCast]; exact_mod_cast hN
    refine (tendsto_e_zero h).congr fun k => ?_
    show _ = (Pi.evalRingHom _ v).comp (algebraMap F (InfiniteAdeleRing F)) (e k)
    simp only [e, map_inv₀, map_add, map_pow, map_natCast, map_one]
  have eF : ∀ v : S, Tendsto (fun k => algebraMap F (v.1.adicCompletion F) (e k)) atTop (𝓝 1) := by
    intro v
    have hm : ((N : ℕ) : 𝓞 F) ∈ v.1.asIdeal := by
      obtain ⟨c, hc⟩ : Ideal.absNorm v.1.asIdeal ∣ N := Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ v.2) _
      rw [hc, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
    have h : ‖((N : ℕ) : v.1.adicCompletion F)‖ < 1 := by
      have := (CellEstimates.absValue_lt_one_iff_mem_asIdeal v.1 ((N : ℕ) : 𝓞 F)).2 hm
      rw [CellEstimates.finitePlaceAbs_eq_norm_embedding] at this
      simpa using this
    have t := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one h).add_const (1 : v.1.adicCompletion F)).inv₀ (by simp))
    rw [zero_add, inv_one] at t
    refine t.congr fun k => ?_
    simp only [e, map_inv₀, map_add, map_pow, map_natCast, map_one]
  have hd := (InfiniteAdeleRing.denseRange_algebraMap F).prodMap (dense_fin S)
  refine dense_iff_closure_eq.2 (Set.eq_univ_of_univ_subset ?_)
  rw [← hd.closure_range]
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨⟨a, b⟩, rfl⟩
  refine mem_closure_of_tendsto (f := fun k : ℕ => (fun a : F => (algebraMap F (InfiniteAdeleRing F) a,
    fun v : S => algebraMap F (v.1.adicCompletion F) a)) (e k * b + (1 - e k) * a)) (b := atTop) ?_
    (Eventually.of_forall fun k => Set.mem_range_self _)
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun v => ?_) (tendsto_pi_nhds.2 fun v => ?_)
  · have := ((eI v).mul_const ((Pi.evalRingHom _ v).comp (algebraMap F (InfiniteAdeleRing F)) b)).add
      (((eI v).const_sub 1).mul_const ((Pi.evalRingHom _ v).comp (algebraMap F (InfiniteAdeleRing F)) a))
    rw [zero_mul, zero_add, sub_zero, one_mul] at this
    refine this.congr fun k => ?_
    show _ = (Pi.evalRingHom _ v).comp (algebraMap F (InfiniteAdeleRing F)) (e k * b + (1 - e k) * a)
    rw [map_add, map_mul, map_mul, map_sub, map_one]
    rfl
  · have := ((eF v).mul_const (algebraMap F (v.1.adicCompletion F) b)).add
      (((eF v).const_sub 1).mul_const (algebraMap F (v.1.adicCompletion F) a))
    rw [sub_self, zero_mul, add_zero, one_mul] at this
    refine this.congr fun k => ?_
    rw [map_add, map_mul, map_mul, map_sub, map_one]

def principalIdeleHom : Fˣ →* (RamanujanSelberg.Ad F)ˣ := Units.map (algebraMap F (RamanujanSelberg.Ad F)).toMonoidHom

theorem rigid (H : Subgroup (RamanujanSelberg.Ad F)ˣ) (hc : IsClosed (H : Set (RamanujanSelberg.Ad F)ˣ)) (hp : ∀ γ, principalIdeleHom γ ∈ H)
    (S : Finset (RamanujanSelberg.Pl F)) (hl : ∀ v, v ∉ S → ∀ x, loc v x ∈ H) (z : (RamanujanSelberg.Ad F)ˣ) : z ∈ H := by
  have hfin : ∀ (V : Finset (RamanujanSelberg.Pl F)), (∀ v ∈ V, v ∉ S) → ∀ x, cut (V : Set (RamanujanSelberg.Pl F)) false x ∈ H := by
    intro V
    induction V using Finset.induction with
    | empty =>
      intro _ x
      convert H.one_mem using 1
      refine Units.ext (ad_ext (fun w => ?_) fun v => evalInfinite_truncateAdele _ _ _ _)
      exact (evalFinite_truncateAdele _ _ _ _).trans (if_neg (by simp))
    | @insert w V hw ih =>
      intro hV x
      have e : cut (↑(insert w V) : Set (RamanujanSelberg.Pl F)) false x =
          cut (V : Set (RamanujanSelberg.Pl F)) false x * loc w (Units.map (evF w) x) := by
        refine Units.ext (ad_ext (fun u => ?_) fun v => ?_)
        · rw [Units.val_mul, map_mul]
          show evF u (truncateAdele _ false (x : RamanujanSelberg.Ad F)) =
            evF u (truncateAdele _ false (x : RamanujanSelberg.Ad F)) * evF u (localToAdele w (evF w (x : RamanujanSelberg.Ad F)))
          rw [evalFinite_truncateAdele, evalFinite_truncateAdele, evalFinite_localToAdele]
          by_cases hu : u = w
          · subst hu
            rw [RestrictedProduct.mulSingle_eq_same]
            simp [hw]
          · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hu]
            simp [hu]
        · show (1 : v.Completion) = 1 * 1
          rw [one_mul]
      rw [e]
      exact H.mul_mem (ih (fun v hv => hV v (Finset.mem_insert_of_mem hv)) x)
        (hl w (hV w (Finset.mem_insert_self w V)) _)
  have hout : ∀ x, cut ((S : Set (RamanujanSelberg.Pl F))ᶜ) false x ∈ H := by
    intro x
    let T : Set (RamanujanSelberg.Pl F) := {w | ¬(evF w (x : RamanujanSelberg.Ad F) ∈ w.adicCompletionIntegers F ∧
      evF w (↑x⁻¹) ∈ w.adicCompletionIntegers F)}
    have hT : T.Finite := Filter.eventually_cofinite.1 ((x : RamanujanSelberg.Ad F).2.2.and (↑x⁻¹ : RamanujanSelberg.Ad F).2.2)
    have key : ∀ (A : Set (RamanujanSelberg.Pl F)) w, w ∉ T → evF w (cut A false x : RamanujanSelberg.Ad F) ∈ w.adicCompletionIntegers F ∧
        evF w (↑(cut A false x)⁻¹) ∈ w.adicCompletionIntegers F := by
      intro A w hw
      rw [← map_inv]
      show (evF w (truncateAdele A false (x : RamanujanSelberg.Ad F)) ∈ _) ∧ evF w (truncateAdele A false (↑x⁻¹)) ∈ _
      rw [evalFinite_truncateAdele, evalFinite_truncateAdele]
      split_ifs
      · exact not_not.1 hw
      · exact ⟨one_mem _, one_mem _⟩
    refine hc.mem_of_tendsto (tendsto_idele (u := fun V : Finset (RamanujanSelberg.Pl F) =>
        cut (↑(V \ S) : Set (RamanujanSelberg.Pl F)) false x) (l := atTop) hT
      (Eventually.of_forall fun V => key _) (key _) (fun w => ?_) fun v => tendsto_const_nhds) ?_
    · refine tendsto_const_nhds.congr' ((eventually_ge_atTop {w}).mono fun V hV => ?_)
      show evF w (truncateAdele _ false (x : RamanujanSelberg.Ad F)) = evF w (truncateAdele _ false (x : RamanujanSelberg.Ad F))
      rw [evalFinite_truncateAdele, evalFinite_truncateAdele]
      have := hV (Finset.mem_singleton_self w)
      simp [this]
    · exact Eventually.of_forall fun V => hfin _ (fun v hv => (Finset.mem_sdiff.1 hv).2) x
  have hsplit : ∀ x : (RamanujanSelberg.Ad F)ˣ, x = cut (S : Set (RamanujanSelberg.Pl F)) true x * cut ((S : Set (RamanujanSelberg.Pl F))ᶜ) false x := by
    intro x
    refine Units.ext (ad_ext (fun w => ?_) fun v => ?_)
    · rw [Units.val_mul, map_mul]
      show _ = evF w (truncateAdele _ _ (x : RamanujanSelberg.Ad F)) * evF w (truncateAdele _ _ (x : RamanujanSelberg.Ad F))
      rw [evalFinite_truncateAdele, evalFinite_truncateAdele]
      by_cases hw : w ∈ (S : Set (RamanujanSelberg.Pl F)) <;> simp [hw]
    · exact (mul_one _).symm
  have hS : cut (S : Set (RamanujanSelberg.Pl F)) true z ∈ H := by
    obtain ⟨v0⟩ : Nonempty (InfinitePlace F) := inferInstance
    have : FirstCountableTopology (InfiniteAdeleRing F) :=
      inferInstanceAs (FirstCountableTopology (∀ v : InfinitePlace F, v.Completion))
    obtain ⟨x, hx, tx⟩ := mem_closure_iff_seq_limit.1
      (dense_all S ((z : RamanujanSelberg.Ad F).1, fun v : S => evF v.1 (z : RamanujanSelberg.Ad F)))
    choose a ha using hx
    replace tx := tx.congr fun k => (ha k).symm
    have tI : ∀ v, Tendsto (fun k => algebraMap F (InfiniteAdeleRing F) (a k) v) atTop (𝓝 (evI v (z : RamanujanSelberg.Ad F))) :=
      tendsto_pi_nhds.1 tx.fst_nhds
    have tF : ∀ v : S, Tendsto (fun k => algebraMap F (v.1.adicCompletion F) (a k)) atTop
        (𝓝 (evF v.1 (z : RamanujanSelberg.Ad F))) :=
      tendsto_pi_nhds.1 tx.snd_nhds
    have h0 : ∀ᶠ k in atTop, a k ≠ 0 := ((tI v0).eventually_ne (evalInfinite_ne_zero z v0)).mono fun k hk e => hk (by
      rw [e, map_zero]; rfl)
    let γ : ℕ → Fˣ := fun k => if h : a k = 0 then 1 else Units.mk0 _ h
    have hγ : ∀ᶠ k in atTop, a k = γ k := h0.mono fun k hk => by simp [γ, dif_neg hk]
    have key : ∀ (x : (RamanujanSelberg.Ad F)ˣ) w, w ∉ (S : Set (RamanujanSelberg.Pl F)) →
        evF w (cut (S : Set (RamanujanSelberg.Pl F)) true x : RamanujanSelberg.Ad F) ∈ w.adicCompletionIntegers F ∧
        evF w (↑(cut (S : Set (RamanujanSelberg.Pl F)) true x)⁻¹) ∈ w.adicCompletionIntegers F := by
      intro x w hw
      rw [← map_inv]
      show (evF w (truncateAdele _ true (x : RamanujanSelberg.Ad F)) ∈ _) ∧ evF w (truncateAdele _ true (↑x⁻¹)) ∈ _
      rw [evalFinite_truncateAdele, evalFinite_truncateAdele, if_neg hw, if_neg hw]
      exact ⟨one_mem _, one_mem _⟩
    refine hc.mem_of_tendsto (tendsto_idele (u := fun k => cut (S : Set (RamanujanSelberg.Pl F)) true (principalIdeleHom (γ k)))
      (l := atTop) S.finite_toSet (Eventually.of_forall fun k => key _) (key _) (fun w => ?_) fun v => ?_) ?_
    · show Tendsto (fun k => evF w (truncateAdele _ true (principalIdeleHom (γ k) : RamanujanSelberg.Ad F))) atTop (𝓝 (evF w (truncateAdele _ true (z : RamanujanSelberg.Ad F))))
      simp only [evalFinite_truncateAdele]
      by_cases hw : w ∈ (S : Set (RamanujanSelberg.Pl F))
      · simp only [if_pos hw]
        refine (tF ⟨w, hw⟩).congr' (hγ.mono fun k hk => ?_)
        rw [hk]
        rfl
      · simp only [if_neg hw]
        exact tendsto_const_nhds
    · refine (tI v).congr' (hγ.mono fun k hk => ?_)
      rw [hk]
      rfl
    · refine Eventually.of_forall fun k => ?_
      rw [eq_mul_inv_of_mul_eq (hsplit (principalIdeleHom (γ k))).symm]
      exact H.mul_mem (hp _) (H.inv_mem (hout _))
  rw [hsplit z]
  exact H.mul_mem hS (hout z)

end ArtinGaloisProofs.F8B_cen
