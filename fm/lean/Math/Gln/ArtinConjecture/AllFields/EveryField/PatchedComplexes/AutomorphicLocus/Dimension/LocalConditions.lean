import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.PoitouTate
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InnerPoints.RigidFlags
noncomputable section
namespace ArtinAllFields.EF.Sh.AutomorphicLocus.LocusDimension
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function Module RankInduction₂.InnerPoints TrivSqZeroExt
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {v : F.Prime} {A k G V : Type} [CommRing A] [IsCNL A] [Field k] [Algebra A k] [Group G]
  [AddCommGroup V] [Module k V] {s : Bool}

theorem exists_test (N : Submodule k V) [FiniteDimensional k N] {m} (e : finrank k N = m) : ∃ Φ : V →ₗ[k] Fin m → k, ∀ x ∈ N, Φ x = 0 → x = 0 := by
  have b := (finBasisOfFinrankEq k N e).equivFun
  obtain ⟨Φ, h⟩ := b.toLinearMap.exists_extend
  exact ⟨Φ, fun x m z => congrArg Subtype.val (b.map_eq_zero_iff.1 ((LinearMap.congr_fun h ⟨x, m⟩).symm.trans z))⟩

theorem out_or {i l : Fin (n + 1)} : i ≠ l ↔ Out s i l ∨ Out s l i := by cases s <;> simp [Out, eq_comm]

omit [Group G] in
theorem tri_ind (H : G → Mat n k) (h : ∀ i l, Out s i l → (∀ c ∈ tri n k s, ∀ g, (c * H g) i l = c i i * H g i l ∧ (H g * c) i l = H g i l * c l l) → ∀ g, H g i l = 0) (g) :
    H g ∈ tri n k s := by
  suffices ∀ (d : ℕ) (i l : Fin (n + 1)), n < d + (i.1 - l.1) + (l.1 - i.1) ∧ Out s i l → ∀ g, H g i l = 0 from fun i l o => this (n + 1) i l ⟨by omega, o⟩ g
  intro d
  induction d with
  | zero => rintro i l ⟨a, -⟩; omega
  | succ d ih =>
    rintro i l ⟨a, o⟩
    refine h i l o fun c t g => ⟨?_, ?_⟩ <;> rw [Matrix.mul_apply] <;> refine Fintype.sum_eq_single _ fun m ne => ?_ <;> obtain x | x := (out_or (s := s)).1 ne
    · simp [t _ _ x, ih m l (by cases s <;> simp [Out] at o x ⊢ <;> omega)]
    · simp [t _ _ x]
    · simp [t _ _ x]
    · simp [ih i m (by cases s <;> simp [Out] at o x ⊢ <;> omega)]

def diagHom (c : G →* Mat n k) (t : ∀ g, c g ∈ tri n k s) (i : Fin (n + 1)) : G →* k := ⟨⟨(c · i i), by simp⟩, fun g h => by
  simp only [map_mul, Matrix.mul_apply]
  exact Fintype.sum_eq_single _ fun m ne => by obtain x | x := (out_or (s := s)).1 ne <;> simp [t _ _ _ x]⟩

def ad (c : G → Mat n k) : Mat n k →ₗ[k] G → Mat n k := .pi fun g => .mulRight k (c g) - .mulLeft k (c g)
omit [Group G] in
theorem ad_apply (c : G → Mat n k) (x g) : ad c x g = x * c g - c g * x := rfl

theorem card_out : Fintype.card {x : Fin (n + 1) × Fin (n + 1) // Out s x.1 x.2} = (n + 1).choose 2 := by
  have : Fintype.card {x : Fin (n + 1) × Fin (n + 1) // x.1 < x.2} = (n + 1).choose 2 := by rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]
  refine (Fintype.card_congr ?_).trans this
  cases s
  exacts [.subtypeEquivRight (by simp [Out]), .subtypeEquiv (.prodComm _ _) (by simp [Out])]

section
variable (hp : (p : A) ∈ maximalIdeal A) (hv : Wild v)
include hp hv

theorem cost_exists_linearMap_root_cocycle_eq_zero (α β : Dec v →* k) (ca : IsCont A α) (cb : IsCont A β) (ne : ∃ g, α g ≠ epsChar F.G A k g.1 * β g) :
    ∃ Φ : (Dec v → k) →ₗ[k] Fin (v.place.locDeg F.G + 1) → k, ∀ z, IsCont A z → (∀ g h, z (g * h) = z g * β h + α g * z h) → Φ z = 0 → ∀ g, z g = 0 := by
  obtain ⟨e, ec, su, ee⟩ : ∃ e : Tate.Loc F.G v.place →* Dec v, Continuous e ∧ Surjective e ∧ ∀ g, epsChar F.G A k (e g).1 = epsChar _ A k g :=
    ⟨.mk' (fun g => ⟨⟨g, g.2.2⟩, g.2.1⟩) fun _ _ => rfl, (continuous_subtype_val.subtype_mk _).subtype_mk _, fun g => ⟨⟨g.1, g.2, g.1.2⟩, rfl⟩,
      fun g => by unfold epsChar; split_ifs <;> rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : Dec v →* kˣ, ∀ g, χ g = α g * β g⁻¹ := ⟨α.toHomUnits * β.toHomUnits⁻¹, fun _ => rfl⟩
  have nz (β : Dec v →* k) g : β g ≠ 0 := (β.toHomUnits g).ne_zero
  let r := MatRep.ofChar (χ.comp e)
  have t : Tate.IsTate A r (r.tate A) := ⟨hp, .ofChar (((ca.mul (cb.comp continuous_inv)).comp ec).congr fun _ => (hχ _).symm), rfl⟩
  obtain ⟨fd, d⟩ := t.finrank_contCocycles
  have : (r.tate A).lin.invariants = ⊥ := eq_bot_iff.2 fun x h => funext fun () => by_contra fun (x0 : x () ≠ 0) => by
    obtain ⟨g, ne⟩ := su.exists.1 ne
    have : epsChar _ A k g * (β (e g) * (α (e g))⁻¹) = 1 := by simpa [MatRep.tate_apply, Matrix.mulVec, dotProduct, r, hχ, x0] using congrFun (h g) ()
    rw [← mul_assoc, mul_inv_eq_one₀ (nz _ _)] at this
    exact ne (by rw [ee, this])
  rw [this, finrank_bot, Dual.pDeg, if_pos (show v.place ∈ pPlaces p from hv), Fintype.card_unit, zero_add, mul_one, add_comm] at d
  obtain ⟨Φ, H⟩ := exists_test _ d
  refine ⟨Φ ∘ₗ .pi fun g => .pi fun _ => β (e g)⁻¹ • .proj (e g), fun z c m o => su.forall.2 fun g => ?_⟩
  refine (mul_eq_zero.1 (congrFun₂ (H (fun g _ => β (e g)⁻¹ * z (e g)) ⟨fun g h => ?_, .pi fun _ => ((cb.comp continuous_inv).mul c).comp ec, nofun⟩ o) g ())).resolve_left (nz _ _)
  have := nz β (e g); have := nz β (e h)
  ext; simp [m, Matrix.mulVec, dotProduct, r, hχ]; field_simp

theorem cost_exists_linearMap_cocycle_sub_ad_mem_tri (c : Dec v →* Mat n k) (co : IsCont A c) (t : ∀ g, c g ∈ tri n k s) (ne : Pairwise fun i l => ∃ g, c g i i ≠ c g l l)
    (ne' : Pairwise fun i l => ∃ g, c g i i ≠ epsChar F.G A k g.1 * c g l l) : ∃ Φ : (Dec v → Mat n k) →ₗ[k] Fin (v.place.locDeg F.G * (n + 1).choose 2) → k,
      ∀ H, IsCont A H → (∀ g h, H (g * h) = H g * c h + c g * H h) → Φ H = 0 → ∃ x, ∀ g, H g - ad c x g ∈ tri n k s := by
  have en {H : Dec v → Mat n k} (h : IsCont A H) i l : IsCont A (H · i l) := h.map (Matrix.entryLinearMap A k i l)
  let I := {x : Fin (n + 1) × Fin (n + 1) // Out s x.1 x.2}
  obtain ⟨Ψ, key⟩ : ∃ Ψ : (Dec v → Mat n k) →ₗ[k] I → Fin (v.place.locDeg F.G + 1) → k,
      ∀ H, IsCont A H → (∀ g h, H (g * h) = H g * c h + c g * H h) → Ψ H = 0 → ∀ g, H g ∈ tri n k s := by
    choose Φ h using fun x : I => cost_exists_linearMap_root_cocycle_eq_zero hp hv (diagHom c t x.1.1) (diagHom c t x.1.2) (en co _ _) (en co _ _) (ne' (out_or.2 (.inl x.2)))
    exact ⟨.pi fun x => Φ x ∘ₗ (Matrix.entryLinearMap k k x.1.1 x.1.2).compLeft _, fun H cH m z => tri_ind H fun i l o e =>
      h ⟨(i, l), o⟩ _ (en cH i l) (fun g h => by rw [m, Matrix.add_apply, (e _ (t h) g).2, (e _ (t g) h).1]; rfl) (congrFun z ⟨(i, l), o⟩)⟩
  replace key H (a : IsCont A H) (m : ∀ g h, H (g * h) = H g * c h + c g * H h) x (z : Ψ (ad c x) = Ψ H) :=
    key (H - ad c x) (a.sub (((IsCont.const x).mul co).sub (co.mul (.const x)))) (fun g h => by simp only [Pi.sub_apply, ad_apply, m, map_mul]; noncomm_ring) (by rw [map_sub, z, sub_self])
  obtain ⟨u, hu⟩ : ∃ u : (I → k) →ₗ[k] Mat n k, ∀ x (a : I), u x a.1.1 a.1.2 = x a :=
    ⟨(Matrix.ofLinearEquiv k).toLinearMap ∘ₗ .pi fun i => .pi fun l => if o : Out s i l then .proj ⟨(i, l), o⟩ else 0, fun x a => by simp [a.2]⟩
  have inj : Injective (Ψ ∘ₗ ad c ∘ₗ u) := (injective_iff_map_eq_zero _).2 fun x z => funext fun a => (hu x a).symm.trans <| by
    refine tri_ind (fun _ : Unit => u x) (fun i l o e _ => ?_) () _ _ a.2
    obtain ⟨g, ne⟩ := ne (out_or.2 (.inl o))
    have := key 0 (.const _) (by simp) (u x) (z.trans Ψ.map_zero.symm) g i l o
    simp [ad_apply, e _ (t g) ()] at this
    exact mul_left_cancel₀ (sub_ne_zero.2 ne) (by linear_combination this)
  have d := (Ψ ∘ₗ ad c ∘ₗ u).range.finrank_quotient_add_finrank
  rw [LinearMap.finrank_range_of_inj inj, finrank_pi, finrank_pi_fintype, finrank_fin_fun, Finset.sum_const, Finset.card_univ, card_out, smul_eq_mul, mul_comm, add_one_mul] at d
  have b := (finBasisOfFinrankEq k _ (add_right_cancel d)).equivFun
  refine ⟨b.toLinearMap ∘ₗ Submodule.mkQ _ ∘ₗ Ψ, fun H a m z => ?_⟩
  obtain ⟨x, e⟩ := (Submodule.Quotient.mk_eq_zero _).1 (b.map_eq_zero_iff.1 z)
  exact ⟨u x, key H a m _ e⟩
end

theorem cost_exists_linearMap_traceless_cocycle_eq_zero (X : G →* Mat n k) (sp : Submodule.span k (.range X) = ⊤) : ∃ m < (n + 1) * (n + 1), ∃ Φ : (G → Mat n k) →ₗ[k] Fin m → k,
    ∀ H, (∀ g h, H (g * h) = H g * X h + X g * H h) → (∀ g, (H g).trace = 0) → Φ H = 0 → H = 0 := by
  obtain ⟨Φ, h⟩ := exists_test (ad X).range rfl
  refine ⟨_, ?_, Φ, fun H m z => h H ?_⟩
  · have a := (ad X).finrank_range_add_finrank_ker
    have b : finrank k (ad X).ker ≠ 0 := fun e => one_ne_zero (α := Mat n k) ((Submodule.finrank_eq_zero.1 e).le (funext fun g => by simp [ad_apply]))
    simp only [finrank_matrix, Fintype.card_fin, finrank_self] at a; omega
  let N := Submodule.span k (.range fun g => (X g, H g))
  have st g : ∀ a ∈ N, (X g * a.1, H g * a.1 + X g * a.2) ∈ N := fun a h =>
    (Submodule.span_le (s := .range fun g => (X g, H g)) (p := N.comap ((LinearMap.mulLeft k (X g) ∘ₗ .fst _ _ _).prod ((LinearMap.mulLeft k (H g)).coprod (.mulLeft k (X g)))))).2
      (Set.range_subset_iff.2 fun h => Submodule.mem_comap.2 (Submodule.subset_span ⟨g * h, by simp [m]⟩)) h
  have tr : N ≤ (Matrix.traceLinearMap _ k k ∘ₗ .snd k (Mat n k) (Mat n k)).ker := Submodule.span_le.2 (Set.range_subset_iff.2 z)
  have un a (h : a ∈ N) (o : a.1 = 0) : a.2 = 0 := Matrix.ext_iff_trace_mul_left.2 fun x => by
    simpa using LinearMap.congr_fun (LinearMap.ext_on_range (f := Matrix.traceLinearMap _ k k ∘ₗ .mulRight k a.2) (g := 0) sp fun g => by simpa [o] using tr (st g a h)) x
  have su : N.map (.fst k _ _) = ⊤ := by rw [Submodule.map_span, ← Set.range_comp]; exact sp
  have (i : Fin (n + 1)) : ∃ a ∈ N, a.1 = .single i 0 1 := su.ge Submodule.mem_top
  choose a mem e using this
  refine ⟨.of fun l i => (a i).2 l 0, ?_⟩
  ext g l i
  have := congrFun₂ (un _ (sub_mem (st g _ (mem i)) (N.sum_mem (t := .univ) fun j _ => N.smul_mem (X g j i) (mem j)))
    (by ext x y; simp [e, Prod.fst_sum, Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply, ite_and])) l 0
  simp [e, Matrix.single_apply, Prod.snd_sum, Matrix.sum_apply, Matrix.mul_apply, mul_comm (X g _ i)] at this
  simp only [ad_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply]; linear_combination -this

def du (a b : Mat n k) : Mat n (DualNumber k) := a.map inl + b.map inr
@[simp] theorem fst_dualMatrix (a b : Mat n k) : fs (du a b) = a := by ext; simp [fs_apply, du, -map_add]
@[simp] theorem sn_du_eq_snd (a b : Mat n k) : sn (du a b) = b := by ext; simp [sn_apply_eq_snd, du, -map_add]
theorem fs_smul (c : DualNumber k) (a : Mat n (DualNumber k)) : fs (c • a) = c.fst • fs a := by ext; simp [fs_apply]
theorem snd_smul_dualMatrix (c : DualNumber k) (a : Mat n (DualNumber k)) : sn (c • a) = c.fst • sn a + c.snd • fs a := by ext; simp [fs_apply, sn_apply_eq_snd]

theorem cost_exists_linearMap_chart_eq_one_add_sum (X : G →* Mat n k) {D : Set G} {τ φ} (co : ∀ g ∈ D, Commute g τ ∧ Commute g φ) {η₀ : Fin (n + 1) → k} (ch : X τ = 1 + ∑ i, η₀ i • (X φ - 1) ^ i.1) :
    ∃ Φ : (G → Mat n k) × (Fin (n + 1) → k) →ₗ[k] Fin (finrank k (Subalgebra.centralizer k (X '' D)).toSubmodule) → k,
      ∀ (r : G →* Mat n (DualNumber k)) (η : Fin (n + 1) → DualNumber k), (∀ g, fs (r g) = X g) → (∀ i, (η i).fst = η₀ i) →
        Φ (fun g => sn (r g), fun i => (η i).snd) = 0 → r τ = 1 + ∑ i, η i • (r φ - 1) ^ i.1 := by
  obtain ⟨Φ, h⟩ := exists_test (Subalgebra.centralizer k (X '' D)).toSubmodule rfl
  have (i : ℕ) : ∃ L : Mat n k →ₗ[k] Mat n k, ∀ a, fs a = X φ → sn ((a - 1) ^ i) = L (sn a) := by
    induction i with
    | zero => exact ⟨0, by simp [dualNumberSndMatrix_one]⟩
    | succ i ih =>
      obtain ⟨L, h⟩ := ih
      exact ⟨.mulLeft k ((X φ - 1) ^ i) + .mulRight k (X φ - 1) ∘ₗ L, fun a e => by simp [pow_succ, dualNumberSndMatrix_mul, h a e, e, dualNumberSndMatrix_one]⟩
  choose L hL using this
  refine ⟨Φ ∘ₗ .coprod (.proj τ - ∑ i, η₀ i • L i ∘ₗ .proj φ) (-Fintype.linearCombination k fun i : Fin (n + 1) => (X φ - 1) ^ i.1), fun r η a b z => sub_eq_zero.1 ?_⟩
  have f : fs (r τ - (1 + ∑ i, η i • (r φ - 1) ^ i.1)) = 0 := by simp [fs_smul, a, b, ch]
  refine dualNumber_matrix_ext f (h _ (Set.forall_mem_image.2 fun g m => ?_) ((congrArg Φ ?_).trans z))
  · have : Commute (r g) (r τ - (1 + ∑ i, η i • (r φ - 1) ^ i.1)) := ((co g m).1.map r).sub_right ((Commute.one_right _).add_right
      (.sum_right _ _ _ fun i _ => ((((co g m).2.map r).sub_right (.one_right _)).pow_right _).smul_right _))
    simpa only [dualNumberSndMatrix_mul, f, a, mul_zero, zero_mul, add_zero, zero_add] using congrArg sn this.eq
  · simp [snd_smul_dualMatrix, dualNumberSndMatrix_one, a, b, hL _ _ (a φ), Finset.sum_add_distrib, Fintype.linearCombination_apply]; abel

end ArtinAllFields.EF.Sh.AutomorphicLocus.LocusDimension
