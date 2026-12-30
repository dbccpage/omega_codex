import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevels
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
noncomputable section
namespace ArtinAllFields.EF
open ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime] {g x : 𝔾 p} {w : Place p} {s : PadicAbsoluteGaloisGroup₂ p}

namespace Const
variable (C : Const p)

theorem eps_dec : eps p (C.B.dec g s) = eps p (C.B.dec₀ s) := by simp [ArtinSoluble.L.Base.dec_apply]
theorem sgn_inv : C.sgn g⁻¹ = C.sgn g := funext fun _ => by simp

theorem place_mem_P : C.B.place g ∈ C.E.P ↔ g ∈ C.E.E := by
  rw [← one_mul g, C.B.place_mul, ← C.v_eq, C.E.smul_v_mem_P, one_mul]; exact inv_mem_iff

theorem place_mem_image (P : (Fin 3 → ℤˣ) → Prop) : C.B.place g ∈ C.B.place '' {g | P (C.sgn g)} ↔ P (C.sgn g) := by
  refine ⟨fun ⟨a, h, e⟩ => ?_, fun h => ⟨g, h, rfl⟩⟩
  obtain ⟨s, rfl⟩ := C.B.place_eq_iff.1 e
  have h : P _ := h
  rwa [map_mul, ← C.B.dec_one, C.sgn_dec, one_mul] at h

theorem place_mem_oct_iff_sgn_eq {t} : C.B.place g ∈ C.wildPlacesOfSign t ↔ C.sgn g = t := C.place_mem_image (· = t)
theorem place_mem_V : C.B.place g ∈ C.V ↔ C.sgn g = 1 := C.place_mem_oct_iff_sgn_eq
theorem place_mem_half : C.B.place g ∈ C.half ↔ C.sgn g 0 = -1 := C.place_mem_image (· 0 = -1)
theorem V_subset : C.V ⊆ pPlaces p := fun _ ⟨_, _, e⟩ => e ▸ C.B.place_mem _
theorem half_subset : C.half ⊆ pPlaces p := fun _ ⟨_, _, e⟩ => e ▸ C.B.place_mem _
theorem notMem_half (h : w ∈ C.V) : w ∉ C.half := by
  obtain ⟨g, h : _ = _, rfl⟩ := h
  rw [place_mem_half, h]; decide

theorem h_rev (i : Fin C.N) : C.h i.rev = -C.h i := by
  have := i.2
  rw [h, h, ← mul_neg, Fin.val_rev]; congr 1; simp only [N] at *; omega
theorem two_le_κ : 2 ≤ C.κ := Nat.le_of_dvd C.κ_pos (dvd_of_mul_right_dvd C.dvd_κ)
theorem h_gap {i j : Fin C.N} (l : i < j) : C.h j + C.κ ≤ C.h i := by
  have : (i.val : ℤ) + 1 ≤ j.val := by exact_mod_cast l
  unfold h; nlinarith
end Const

namespace Setting
variable (D : Setting p)

theorem k_le_F : D.k ≤ D.F := inf_le_left
theorem k_le_E : D.k ≤ D.E.E := inf_le_right
theorem L_le_K : D.L ≤ D.K.K := inf_le_right
theorem L_le_k : D.L ≤ D.k := D.L_le_K.trans D.K_le_k
theorem L₀_le_k : D.L₀ ≤ D.k := le_inf D.galois.le D.L₀_le_E
theorem mem_L : g ∈ D.L ↔ g ∈ D.L₀ ∧ (p : ℤ_[p]) ^ D.a ∣ eps p g - 1 :=
  ⟨fun h => ⟨h.1, D.K_mu g h.2⟩, fun h => ⟨h.1, D.mem_K g h.1 h.2⟩⟩
theorem mem_Γ : g ∈ D.Γ ↔ g ∈ D.L₀ ∧ eps p g = 1 := .rfl
theorem Γ_le_L : D.Γ ≤ D.L.toSubgroup := fun _ h => D.mem_L.2 ⟨h.1, by simp [(D.mem_Γ.1 h).2]⟩
theorem Γ_le_K : D.Γ ≤ D.K.G := D.Γ_le_L.trans D.L_le_K
theorem isClosed_Γ : IsClosed (D.Γ : Set (𝔾 p)) := D.L₀.isClosed.inter ((isClosed_singleton (x := 1)).preimage (eps p).continuous)
theorem galois_L : IsGaloisExt D.F.toSubgroup D.L :=
  ⟨D.L_le_K.trans D.K_le_F, fun g hg x h => D.mem_L.2 ⟨D.galois.conj_mem g hg x h.1, by simpa using D.K_mu x h.2⟩⟩
theorem galois_Γ : IsGaloisExt D.F.toSubgroup D.Γ :=
  ⟨D.Γ_le_K.trans D.K_le_F, fun g hg x h => D.mem_Γ.2 ⟨D.galois.conj_mem g hg x h.1, by simpa using h.2⟩⟩
theorem galois_k : IsGaloisExt D.F.toSubgroup D.k := ⟨D.k_le_F, fun g hg x h =>
  ⟨mul_mem (mul_mem hg h.1) (D.F.inv_mem hg), (Subgroup.normal_of_index_eq_two D.E.index_eq).conj_mem x h.2 g⟩⟩
theorem c_mem : complexConjugation p ∈ D.F := by simpa using D.real 1
theorem complex_k : TotallyComplex D.k.toSubgroup := D.E.complex.mono D.k_le_E
theorem c_notMem : complexConjugation p ∉ D.k := by simpa using D.complex_k 1
theorem fixed_Γ : IsFixedField D.Γ := fun g h => D.mem_Γ.2 ⟨D.fixed g h, by
  rw [eps, ContinuousMonoidHom.comp_toFun, h, map_one]⟩
theorem fixed_K : IsFixedField D.K.G := fun g h => D.Γ_le_K (D.fixed_Γ g h)

theorem central (hx : x ∈ D.L₀) (hg : g ∈ D.F) : g * x * g⁻¹ * x⁻¹ ∈ D.Γ :=
  D.mem_Γ.2 ⟨mul_mem (D.galois.conj_mem g hg x hx) (inv_mem hx), by simp⟩

theorem coprime_K : ¬ p ∣ D.L.toSubgroup.relIndex D.K.G := fun h => D.coprime <| h.trans <| by
  have : (D.L₀.toSubgroup.subgroupOf D.F).Normal := ⟨fun x h g => D.galois.conj_mem g g.2 x h⟩
  refine (dvd_of_eq ?_).trans ((D.L₀.toSubgroup.subgroupOf D.F).relIndex_dvd_index_of_normal (D.K.G.subgroupOf D.F))
  rw [Subgroup.relIndex_subgroupOf D.K_le_F]
  exact Subgroup.inf_relIndex_right ..

section
variable {M : LimitField p} (l : D.L ≤ M) (f : M ≤ D.F)
include l f
theorem dec_mem_iff : D.B.dec g s ∈ M ↔ D.B.dec g s ∈ D.F := ⟨(f ·), fun h => l ⟨D.dec_mem g s h, D.dec_mem_K g h⟩⟩
theorem fld_eq (g : 𝔾 p) : D.B.fld M g = D.𝒦 g := congrArg IntermediateField.fixedField (Subgroup.ext fun _ => D.dec_mem_iff l f)
theorem le_locDeg (h : w ∈ pPlaces p) : 100 * (3 * D.N) ^ 4 ≤ w.locDeg M := by
  obtain ⟨g, -, rfl⟩ := D.B.exists_place h
  rw [← D.B.finrank_fld, D.fld_eq l f]; exact D.deg_ge g
end

instance : HasQuad (D.𝒦 g) := D.fld_eq D.L_le_k D.k_le_F g ▸ inferInstance

@[simp] theorem coe_loc (s) : (D.loc g s : 𝔾 p) = D.B.dec g s := rfl
theorem loc_mem (s) : (D.loc g s : 𝔾 p) ∈ (D.B.place g).D := D.B.mem_D.2 ⟨s, rfl⟩
theorem exists_loc (h : x ∈ (D.B.place g).D) (f : x ∈ D.F) : ∃ s, (D.loc g s : 𝔾 p) = x := by
  obtain ⟨s, rfl⟩ := D.B.mem_D.1 h
  exact ⟨⟨s, D.mem_𝒦.2 f⟩, rfl⟩
theorem split (h : w ∈ pPlaces p) : w.Split D.F D.L := fun x hx => by
  obtain ⟨g, -, rfl⟩ := D.B.exists_place h
  obtain ⟨s, rfl⟩ := D.exists_loc hx.1 hx.2
  exact (D.dec_mem_iff le_rfl D.galois_L.le).2 (D.mem_𝒦.1 s.2)

theorem exists_witness (h : w ∈ pPlaces p) : ∃ x : D.K.G, ↑x ∈ w.D ∧ (eps p x : ℤ_[p]) = 1 + p ^ D.a := by
  obtain ⟨g, -, rfl⟩ := D.B.exists_place h
  obtain ⟨u, e⟩ := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-(p : ℤ_[p]) ^ D.a) (by
    rw [mem_nonunits_iff, IsUnit.neg_iff, isUnit_pow_iff D.a_pos.ne']; exact PadicInt.prime_p.not_unit)
  obtain ⟨s, m, k⟩ := (D.eps_loc g u).1 (by simp [e])
  exact ⟨D.loc g ⟨s, D.mem_𝒦.2 m⟩, D.loc_mem _, by rw [coe_loc, k, e, sub_neg_eq_add]⟩

theorem q_eq : D.K.q = p ^ D.a := congrArg (p ^ ·) <| IsGreatest.csSup_eq ⟨D.K_mu, fun n h => by
  obtain ⟨x, -, e⟩ := D.exists_witness D.E.v_mem
  have := h x x.2
  rwa [e, add_sub_cancel_left, pow_dvd_pow_iff PadicInt.prime_p.ne_zero PadicInt.prime_p.not_unit] at this⟩

theorem f1 : D.K.F1 := fun w h => by
  obtain ⟨x, m, e⟩ := D.exists_witness h
  have e : (D.K.ε x : ℤ_[p]) = 1 + D.K.q * 1 := e.trans (by simp [q_eq])
  have k : _ = 1 + D.K.q * D.K.dε x := Classical.epsilon_spec (p := fun c => (D.K.ε x : ℤ_[p]) = 1 + D.K.q * c) ⟨1, e⟩
  have := mul_left_cancel₀ (by simp [q_eq, NeZero.ne p]) (add_left_cancel (k.symm.trans e))
  exact ⟨x, m, by simp [Fld.σ, this]⟩

@[reducible] def extend {F' : LimitField p} (h : D.IsExt F') : Setting p where
  toConst := D.toConst
  F := F'
  L₀ := D.L₀ ⊓ F'
  K := D.K.extend (D.K.K ⊓ F') inf_le_left
  real := h.real
  sgn_F g m := D.sgn_F g (h.le m)
  k_le_E₀ := (inf_le_inf_right _ h.le).trans D.k_le_E₀
  fixed g e := ⟨D.fixed g e, h.fixed g e⟩
  galois := ⟨fun _ m => m.2, fun g m x n => ⟨D.galois.conj_mem g (h.le m) x n.1, mul_mem (mul_mem m n.2) (F'.inv_mem m)⟩⟩
  L₀_le_E := inf_le_left.trans D.L₀_le_E
  coprime k := D.coprime <| k.trans <| by
    have : (D.L₀.toSubgroup.subgroupOf D.F).Normal := ⟨fun x h g => D.galois.conj_mem g g.2 x h⟩
    refine (dvd_of_eq ?_).trans ((D.L₀.toSubgroup.subgroupOf D.F).relIndex_dvd_index_of_normal (F'.toSubgroup.subgroupOf D.F))
    rw [Subgroup.relIndex_subgroupOf h.le]
    exact Subgroup.inf_relIndex_right ..
  eps_onto u := by
    obtain ⟨g, m, rfl⟩ := D.eps_onto u
    obtain ⟨x, f, e⟩ := h.disjoint g (D.galois.le m)
    rw [mem_Γ, mul_mem_cancel_right m, inv_mem_iff, map_mul, map_inv, inv_mul_eq_one] at e
    exact ⟨x, ⟨e.1, f⟩, e.2⟩
  K_le_F := inf_le_right
  K_mu g m := D.K_mu g m.1
  mem_K g m e := ⟨D.mem_K g m.1 e, m.2⟩
  dec_mem g s m := ⟨D.dec_mem g s (h.le m), m⟩
  eps_loc g u := (D.eps_loc g u).trans (exists_congr fun s => and_congr_left' ⟨h.split g s, (h.le ·)⟩)
  deg_ge g := by
    rw [show D.B.fld F' g = D.𝒦 g from congrArg IntermediateField.fixedField (Subgroup.ext fun s => ⟨(h.le ·), h.split g s⟩)]
    exact D.deg_ge g

def all : D.Cls where
  set := {w | w.IsMoving ∧ w.D ≤ D.Γ}
  stable g m w h := ⟨Place.isMoving_smul.2 h.1, fun x k => by
    simpa [mul_assoc] using D.galois_Γ.conj_mem g m _ (h.2 (Place.mem_D_smul.1 k))⟩
  moving _ h := h.1
  split _ h := h.2
  dense g m M X fin := by
    obtain ⟨w, φ, a, b, c, d, e⟩ := chebotarevQ g (Set.countable_singleton M) fin.countable
    refine ⟨w, ⟨a, fun x h => ?_⟩, b, (e M rfl).1, φ, c, (e M rfl).2⟩
    exact Place.IsFrob.D_le (K := ⊤) (Place.isFrob_top.2 c) D.isClosed_Γ (fun y k => D.fixed_Γ y (a.toAbsoluteGalois_eq_one_of_mem_inertia k.1))
      (Place.Aux.mem m (D.fixed_Γ _ (by simp [d]))) ⟨h, trivial⟩

namespace Cls
variable {D} {A : D.Cls}

theorem isDeep (h : w ∈ A.set) (M : Subgroup (𝔾 p)) : w.IsDeep M := ⟨A.moving w h, fun _ m => (A.split w h m.1).2⟩

instance : OrderBot A.Level where
  bot := ⟨⟨_, isLevel_pPlaces _⟩, (isLevel_pPlaces _).stable, fun _ => .inl⟩
  bot_le S := S.1.isLevel.pPlaces_subset

def Level.add (S : A.Level) (h : w ∈ A.set) : A.Level :=
  ⟨⟨S.1.set ∪ w.prime D.F, S.1.isLevel.union ((w.isPrimeSet_prime _).mono D.K_le_F)⟩,
    fun g m v => Or.imp (S.2.1 g m v) ((w.isPrimeSet_prime _).1 g m v),
    fun v m => Or.elim m (S.2.2 v) fun ⟨g, m, e⟩ => .inr (e ▸ A.stable g m w h)⟩

theorem Level.le_add (S : A.Level) (h : w ∈ A.set) : S ≤ S.add h := fun _ => Or.inl
theorem Level.mem_add (S : A.Level) (h : w ∈ A.set) : w ∈ (S.add h).1 := Or.inr (w.mem_prime_self _)
theorem Level.isDeep (S : A.Level) : S.1.IsDeep := fun w h => (S.2.2 w h).imp_right (Cls.isDeep · _)
theorem Level.isLevel (S : A.Level) : ArtinSoluble.IsLevel D.F S.1.set := ⟨⟨S.2.1, S.1.isLevel.finite⟩, S.1.isLevel.pPlaces_subset⟩
theorem Level.split (S : A.Level) (h : w ∈ S.1) : w.Split D.F D.L :=
  (S.2.2 w h).elim D.split fun m _ k => D.Γ_le_L (A.split w m k.1)
end Cls
end Setting
end ArtinAllFields.EF
