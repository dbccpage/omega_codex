import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Residue
import Gln.AnabelianGeometry.CoveringTowers.Exact.Fixed.Preliminaries
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Integral
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Basic

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Fixed

open Iwasawa Tower.Profinite

variable {p : ℕ} [Fact p.Prime] {T : Type} [CommGroup T] [TopologicalSpace T]

def HoldsNearIdentity (P : (T →ₜ* T) → Prop) : Prop :=
  ∀ N : OpenNormalSubgroup T, ∃ φ, P φ ∧ (∀ y, φ y = y → y = 1) ∧ ∀ y, φ y / y ∈ N

theorem HoldsNearIdentity.mono {P P' : (T →ₜ* T) → Prop} (h : HoldsNearIdentity P) (hP : ∀ φ, P φ → P' φ) :
    HoldsNearIdentity P' :=
  fun N => (h N).imp fun φ => And.imp_left (hP φ)

variable [IsTopologicalGroup T] [CompactSpace T]

theorem p_dvd_of_forall_coeff {a : Iwasawa p T} (h : ∀ N x, (p : ℤ_[p]) ∣ (proj p N a).coeff x) :
    (p : Iwasawa p T) ∣ a := by
  obtain ⟨b, rfl⟩ : a ∈ Set.range fun b : Iwasawa p T => (p : ℤ_[p]) • b := by
    refine (isCompact_range (continuous_const_smul _)).isClosed.closure_subset
      (mem_closure_iff_nhds.2 fun s hs => ?_)
    obtain ⟨N, hN⟩ := exists_fibre_subset hs
    obtain ⟨b, hb⟩ := exists_proj_eq_smul (h N)
    exact ⟨_, hN _ hb.symm, b, rfl⟩
  exact ⟨b, by simp [Algebra.smul_def]⟩

variable [TotallyDisconnectedSpace T]

theorem exists_retraction (δ : T →ₜ* T) (hδ : ∀ y, δ y = 1 → y = 1) (N : OpenNormalSubgroup T) :
    ∃ r : T → T ⧸ N.toSubgroup, Continuous r ∧ ∀ s y, r (s * δ y) = r s * y := by
  obtain ⟨N', hN'⟩ := exists_openNormal_subset
    ((N.isOpen.isClosed_compl.isCompact.image δ.continuous).isClosed.compl_mem_nhds (x := 1)
      fun ⟨y, hy, h⟩ => hy (hδ y h ▸ N.one_mem))
  let f := (QuotientGroup.mk' N'.toSubgroup).comp δ.toMonoidHom
  choose r hr using fun u : T ⧸ N'.toSubgroup =>
    MonoidHom.mem_range.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' (u : _ ⧸ f.range)))
  refine ⟨fun s => r s, QuotientGroup.continuous_mk.comp
    ((continuous_of_discreteTopology (f := r)).comp QuotientGroup.continuous_mk), fun s y => ?_⟩
  have : f ((r (s * f y))⁻¹ * (r s * y)) = 1 := by
    rw [map_mul, map_inv, inv_mul_eq_one, map_mul, hr, hr,
      QuotientGroup.mk_mul_of_mem _ (MonoidHom.mem_range.2 ⟨y, rfl⟩), mul_assoc]
  exact QuotientGroup.eq.2 (by_contra fun h => hN' ((QuotientGroup.eq_one_iff _).1 this) ⟨_, h, rfl⟩)

variable [IsProP p T]

theorem mul_mem_of_holdsNearIdentity {V : AddSubgroup (T → T → ZMod p)}
    (hV : HoldsNearIdentity fun φ : T →ₜ* T =>
      ∀ c : T → ZMod p, Continuous c → (fun x y => c (x * φ y)) ∈ V)
    (N : OpenNormalSubgroup T) (b : T ⧸ N.toSubgroup → ZMod p) :
    ∀ a : T → ZMod p, Continuous a → (fun x y : T => a (x * y) * b y) ∈ V := by
  classical
  have := Fintype.ofFinite (T ⧸ N.toSubgroup)
  refine regular_induction (A := ⊤) (IsProP.isPGroup_quotient p N.toSubgroup N.isOpen)
    (P := fun A => ∀ b ∈ A, ∀ a : T → ZMod p, Continuous a → (fun x y : T => a (x * y) * b y) ∈ V)
    ?_ (fun A l hl ih b hb a ha => ?_) (by simp) b trivial
  · rintro _ rfl a -
    simp only [Pi.zero_apply, mul_zero]
    exact V.zero_mem
  obtain ⟨N', hN'⟩ := exists_forall_sub_mem ⟨a, ha⟩ ⟨⊥, isOpen_discrete _⟩
  replace hN' (x : T) : a (x : T ⧸ N'.toSubgroup).out = a x := sub_eq_zero.1 (hN' x)
  obtain ⟨φ, hφ, hfix, hnear⟩ := hV N'
  obtain ⟨r, hr, hrφ⟩ := exists_retraction ⟨φ.toMonoidHom / .id T, φ.continuous.div' continuous_id⟩
    (fun y h => hfix y (div_eq_one.1 h)) N
  convert V.sub_mem (hφ (fun s => a s * b (r s)) (ha.mul (continuous_of_discreteTopology.comp hr)))
    (V.sum_mem (t := .univ) fun t _ => ih (regular t⁻¹ b - b)
      ⟨A.sub_mem (hl.stable _ b hb) hb, by simp [hl.invariant _ b hb]⟩
      (fun s => a s * if r s = t then 1 else 0)
      (ha.mul ((continuous_of_discreteTopology (f := fun u => if u = t then 1 else 0)).comp hr))) using 1
  ext x y
  have h₀ : x * φ y = x * y * (φ y / y) := by simp
  have h₁ : a (x * φ y) = a (x * y) := by rw [← hN', h₀, QuotientGroup.mk_mul_of_mem _ (hnear y), hN']
  have h₂ : r (x * φ y) = r (x * y) * y := h₀ ▸ hrφ _ y
  simp [h₁, h₂, mul_sub]

theorem p_dvd_sum_coeff_smul {ι : Type} [Fintype ι] {a b : ι → Iwasawa p T}
    (h : HoldsNearIdentity fun φ : T →ₜ* T => (p : Iwasawa p T) ∣ ∑ i, b i * map p φ (a i))
    (N : OpenNormalSubgroup T) (t : T ⧸ N.toSubgroup) :
    (p : Iwasawa p T) ∣ ∑ i, (proj p N (a i)).coeff t • b i := by
  classical
  let V : AddSubgroup (T → T → ZMod p) :=
    { carrier := {F | ∃ B : Iwasawa p T →+ Iwasawa p T →+ ZMod p, Continuous (fun z : _ × _ => B z.1 z.2) ∧
        (∀ x y, B (of p x) (of p y) = F x y) ∧ ∑ i, B (b i) (a i) = 0}
      zero_mem' := ⟨0, continuous_const, by simp, by simp⟩
      add_mem' := fun ⟨B, h₁, h₂, h₃⟩ ⟨B', h₁', h₂', h₃'⟩ =>
        ⟨B + B', h₁.add h₁', by simp [h₂, h₂'], by simp [Finset.sum_add_distrib, h₃, h₃']⟩
      neg_mem' := fun ⟨B, h₁, h₂, h₃⟩ => ⟨-B, h₁.neg, by simp [h₂], by simp [h₃]⟩ }
  have hV := mul_mem_of_holdsNearIdentity (V := V) <| h.mono fun φ ⟨w, hw⟩ c hc => by
    let I := integral p (⟨fun x => (c x).val,
      (continuous_of_discreteTopology (f := fun u : ZMod p => (u.val : ℤ_[p]))).comp hc⟩ : C(T, ℤ_[p]))
    refine ⟨.mk' (fun u => .mk' (fun v => (I (u * map p φ v)).toZMod) (by simp [mul_add]))
      fun _ _ => by ext; simp [add_mul],
      continuous_toZMod.comp (I.continuous.comp (continuous_fst.mul ((continuous_map φ).comp continuous_snd))),
      fun x y => ?_, ?_⟩
    · simp only [AddMonoidHom.mk'_apply, map_of, ← map_mul, I, integral_of, ContinuousMap.coe_mk,
        map_natCast, ZMod.natCast_zmod_val]
    · simp only [AddMonoidHom.mk'_apply]
      rw [← map_sum, ← map_sum, hw, ← nsmul_eq_mul, map_nsmul]
      simp
  refine p_dvd_of_forall_coeff fun N' t' => ?_
  let m (N : OpenNormalSubgroup T) (t : T ⧸ N.toSubgroup) : Iwasawa p T →+ ZMod p :=
    .mk' (fun u => ((proj p N u).coeff t).toZMod) (by simp)
  have hm (N t) : Continuous (m N t) := continuous_toZMod.comp (continuous_coeff N t)
  obtain ⟨B, hB, hof, hsum⟩ : (fun x y => m N' t' (of p x) * m N t (of p y)) ∈ V := by
    have := Fintype.ofFinite (T ⧸ (N ⊓ N').toSubgroup)
    convert V.sum_mem (t := .univ) fun (u : T ⧸ (N ⊓ N').toSubgroup) _ =>
      hV (N ⊓ N') (fun v => if v = u then m N t (of p u.out) else 0) (fun s => m N' t' (of p (s / u.out)))
        ((hm _ _).comp (continuous_of.comp (continuous_div_right' _))) using 1
    ext x y
    have hy := QuotientGroup.eq.1 (QuotientGroup.out_eq' (y : T ⧸ (N ⊓ N').toSubgroup))
    simp only [Finset.sum_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, m,
      AddMonoidHom.mk'_apply, proj_of, QuotientGroup.mk_div, QuotientGroup.mk_mul]
    rw [(QuotientGroup.eq (s := N.toSubgroup)).2 hy.1, (QuotientGroup.eq (s := N'.toSubgroup)).2 hy.2,
      mul_div_cancel_right]
  have h₁ (x : T) : B (of p x) = m N' t' (of p x) • m N t :=
    hom_ext (hB.comp (.prodMk_right _)) ((hm N t).const_mul (m N' t' (of p x))) (hof x)
  have h₂ (v) : B.flip v = m N t v • m N' t' :=
    hom_ext (hB.comp (.prodMk_left _)) ((hm N' t').const_mul (m N t v)) fun x =>
      (DFunLike.congr_fun (h₁ x) v).trans (mul_comm (m N' t' (of p x)) (m N t v))
  rw [← toZMod_eq_zero_iff, ← hsum]
  refine (map_sum (m N' t') _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [← B.flip_apply, h₂]
  simp [m]

end MainClauses.AnabelianReciprocity.Tower.Exact.Fixed
