import Gln.ArtinConjecture.AllFields.BaseChange.Units.CharactersAndRanks
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.BaseChange₃.UnitsAndCharacters
open ArtinSoluble Function DiscreteCohomology Dual
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} (F : Fld E) (N : ℕ) [hN : PP p N]

def tr : Representation ℤ F.G (ZMod N) := 1
def mu : Representation ℤ F.G (ZMod N) := twist F.G (PP.tors N)

variable {F N} {M : ℕ} [PP p M] {w : Place p} {H : Subgroup (𝔾 p)} {x y h k : F.G → ZMod N}

@[simp] theorem tr_apply (g : F.G) (a : ZMod N) : tr F N g a = a := rfl
@[simp] theorem mu_apply (g : F.G) (a : ZMod N) : mu F N g a = rd N (F.ε g : ℤ_[p]) * a := pmul_eq_rd_mul _ _

theorem mu_p : mu F p = tr F p := by
  obtain ⟨n, h0, e⟩ := F.q_spec
  ext g a; simp [F.ε_eq, e, h0.ne']

theorem isDual : IsDual (tr F N) (mu F N) AddMonoidHom.mul := by obtain ⟨n, rfl⟩ := hN.out; exact Aux.AuxiliaryPrimeExistence₃.isDual

theorem mem_B1_tr : x ∈ B1 (tr F N) H ↔ ∀ g : F.G, ↑g ∈ H → x g = 0 :=
  ⟨fun ⟨_, e⟩ g hg => (e g hg).trans (sub_self _), fun e => ⟨0, fun g hg => by simp [e g hg]⟩⟩

theorem smul_mem' {V : Submodule ℤ (F.G → ZMod N)} (c : ZMod N) (hx : x ∈ V) : c • x ∈ V := ZMod.smul_mem hx c

theorem continuous_padicReduction : Continuous (rd N) :=
  continuous_of_mem_Ch (G := Multiplicative ℤ_[p]) (χ := fun x => rd N x.toAdd) (map_add (rd N))

theorem mem_Z1_of_continuous_of_cocycle {ρ : Representation ℤ F.G (ZMod N)} (c : Continuous fun g : ↥(H ⊓ F.G) => x ⟨g, g.2.2⟩)
    (e : ∀ a b : F.G, ↑a ∈ H → ↑b ∈ H → x (a * b) = x a + ρ a (x b)) : x ∈ Z1 ρ H := by
  obtain ⟨U, hU⟩ := Aux.AuxiliaryPrimeExistence₃.exists_open (((IsLocallyConstant.iff_continuous _).2 c).eventually_eq 1)
  refine ⟨⟨U, fun a u ha hu h => ?_⟩, e⟩
  rw [e a u ha hu, show x u = x 1 from hU ⟨u, hu, u.2⟩ h, ← e a 1 ha H.one_mem, mul_one]

theorem continuous_of_smooth (s : SmoothOn H x) : Continuous fun g : ↥(H ⊓ F.G) => x ⟨g, g.2.2⟩ := by
  obtain ⟨U, hU⟩ := s
  refine ((IsLocallyConstant.iff_exists_open _).2 fun a => ⟨{b | a.1⁻¹ * b.1 ∈ U},
    U.isOpen.preimage (by fun_prop), by simp, fun b hb => ?_⟩).continuous
  simpa using hU ⟨a, a.2.2⟩ ⟨_, (a⁻¹ * b).2.2⟩ a.2.1 (a⁻¹ * b).2.1 hb

theorem cast_mem (f : ZMod N →+* ZMod M) (hh : h ∈ Z1 (mu F N) H) : (fun g => f (h g)) ∈ Z1 (mu F M) H :=
  ⟨hh.1.comp₂ hh.1 fun x _ => f x, fun a b ha hb => by simp [hh.2 a b ha hb, map_padicReduction]⟩

theorem cast_mem_tr (f : ZMod N →+* ZMod M) (hh : h ∈ Z1 (tr F N) H) : (fun g => f (h g)) ∈ Z1 (tr F M) H :=
  ⟨hh.1.comp₂ hh.1 fun x _ => f x, fun a b ha hb => by simp [hh.2 a b ha hb]⟩

abbrev pr (w : Place p) (x h : F.G → ZMod N) : ZMod N := pair w AddMonoidHom.mul x h

theorem localPairing_congr (e : ∀ g : F.G, ↑g ∈ w.D → x g = y g) (h) : pr w x h = pr w y h :=
  inv_congr fun a b ha _ => by simp only [cupOneOne, e a ha]

theorem localPairing_add_left₂ (hx : x ∈ Z1 (tr F N) w.D) (hy : y ∈ Z1 (tr F N) w.D) (hh : h ∈ Z1 (mu F N) w.D) :
    pr w (x + y) h = pr w x h + pr w y h := pair_add_left isDual.1 hx hy hh
theorem localPairing_add_right₂ (hx : x ∈ Z1 (tr F N) w.D) (hh : h ∈ Z1 (mu F N) w.D) (hk : k ∈ Z1 (mu F N) w.D) :
    pr w x (h + k) = pr w x h + pr w x k := pair_add_right isDual.1 hx hh hk
theorem localPairing_eq_zero_of_left (hx : ∀ g : F.G, ↑g ∈ w.D → x g = 0) (hh : h ∈ Z1 (mu F N) w.D) : pr w x h = 0 :=
  pair_eq_zero_left isDual.1 (mem_B1_tr.2 hx) hh
theorem localPairing_eq_zero_of_coboundary (hx : x ∈ Z1 (tr F N) w.D) (hh : h ∈ B1 (mu F N) w.D) : pr w x h = 0 :=
  pair_eq_zero_right isDual.1 hx hh
theorem localPairing_map (hx : x ∈ Z1 (tr F N) w.D) (hh : h ∈ Z1 (mu F N) w.D) (f : ZMod N →+ ZMod M) (y k : F.G → ZMod M)
    (e : ∀ a b : F.G, ↑a ∈ w.D → ↑b ∈ w.D → y a * k b = f (x a * h b)) : pr w y k = f (pr w x h) :=
  pair_map isDual.1 hx hh (PP.tors M) f _ y k e
theorem localPairing_smul_left (hx : x ∈ Z1 (tr F N) w.D) (hh : h ∈ Z1 (mu F N) w.D) (c : ZMod N) : pr w (c • x) h = c * pr w x h :=
  localPairing_map hx hh (.mulLeft c) _ _ fun _ _ _ _ => mul_assoc _ _ _
theorem pr_flip (hx : x ∈ Z1 (tr F N) w.D) (hh : h ∈ Z1 (mu F N) w.D) : pr w h x = -pr w x h := by
  have e : (AddMonoidHom.mul : ZMod N →+ _).flip = .mul := AddMonoidHom.ext fun a => AddMonoidHom.ext fun b => mul_comm b a
  have := pair_flip isDual.1 hx hh
  rwa [e] at this

def Unr {A : Type} [Zero A] (x : F.G → A) (w : Place p) : Prop := ∀ g : F.G, ↑g ∈ w.I → x g = 0

variable (N) in
theorem exists_unr {φ : F.G} (hφ : w.IsFrob F.G φ) : ∃ u ∈ Z1 (tr F N) w.D, Unr u w ∧ u φ = 1 := by
  obtain ⟨n, rfl⟩ := hN.out
  obtain ⟨χ, z, a, b⟩ := PoitouTate₃.exists_unr F.K w n
  exact ⟨fun g => χ g, (PoitouTate₃.z1_iff (ρ := tr F _) rfl (fun _ _ => rfl) z.1.e1).2 z, fun g hg => a g hg g.2, by simpa using b φ hφ 1⟩

theorem unr_ext {φ : F.G} (hφ : w.IsFrob F.G φ) (hx : x ∈ Z1 (tr F N) w.D) (hy : y ∈ Z1 (tr F N) w.D) (ux : Unr x w) (uy : Unr y w)
    (e : y φ = 1) (g : F.G) (hg : ↑g ∈ w.D) : x g = (x φ • y) g := by
  obtain ⟨Z, c, hZ⟩ := Aux.AuxiliaryPrimeExistence₃.exists_zeros (sub_mem hx (smul_mem' (x φ) hy))
  refine sub_eq_zero.1 ((hZ g hg).1 (hφ.D_le c (fun j hj => (hZ ⟨j, hj.2⟩ (w.I_le_D hj.1)).2 ?_)
    ((hZ φ hφ.mem_D).2 (by simp [e])) ⟨hg, g.2⟩))
  simp [ux ⟨j, hj.2⟩ hj.1, uy ⟨j, hj.2⟩ hj.1]

theorem tame_mem : (fun g : F.G => rd N (w.tame g)) ∈ Z1 (mu F N) H :=
  mem_Z1_of_continuous_of_cocycle (continuous_padicReduction.comp (w.continuous_tame.comp continuous_subtype_val)) fun a b _ _ => by
    rw [Subgroup.coe_mul, w.tame_mul, map_add, map_mul, mu_apply]; rfl

theorem resDeg_mul_localPairing_tame_add_one (hw : w ∉ pPlaces p) (hu : w.I ≤ F.G) {φ : F.G} (hφ : w.IsFrob F.G φ) (hx : x ∈ Z1 (tr F N) w.D) (ux : Unr x w)
    (e : x φ = 1) : (w.resDeg F.G : ZMod N) * (pr w x (fun g => rd N (w.tame g)) + 1) = 0 := by
  obtain ⟨n, rfl⟩ := hN.out
  obtain ⟨χ, z, h1, h2⟩ := PoitouTate₃.exists_unr ⊤ w n
  obtain ⟨zc, hc⟩ := PoitouTate₃.limitLocalInvariant_tame hw (z.mono fun _ h => ⟨h, trivial⟩) (fun j h => h1 j h trivial)
    fun φ h => by simpa using h2 φ (Place.isFrob_top.2 h) 1
  have hf : F.G.relIndex (w.D ⊓ (⊤ : LimitField p)) = w.resDeg F.G := by
    rw [Place.resDeg, sup_of_le_left (le_inf w.I_le_D hu), Subgroup.inf_relIndex_left, OpenSubgroup.toSubgroup_top, inf_top_eq]
  have hχ : χ φ = w.resDeg F.G := by
    obtain ⟨φ, a, b⟩ := hφ.2
    have a := Place.isFrob_top.2 a
    simpa [h1 _ b trivial, h2 φ a] using z.2 (φ ^ w.resDeg F.G) ⟨pow_mem a.mem_D _, trivial⟩ _ ⟨w.I_le_D b, trivial⟩
  have m : (fun g : F.G => χ g) ∈ Z1 (tr F _) w.D :=
    (PoitouTate₃.z1_iff (ρ := tr F _) rfl (fun _ _ => rfl) z.1.e1).2 (z.mono fun _ h => ⟨h.1, trivial⟩)
  have : pr w (fun g : F.G => rd (p ^ n) (w.tame g)) (fun g => χ g) = _ :=
    PoitouTate₃.E2.inv ⟨zc.1, fun a b ha hb => by
      simp [cupOneOne, z.2 a ⟨ha, trivial⟩ b ⟨hb, trivial⟩, ringHom_apply_eq_rd (PadicInt.toZModPow n)]⟩ (.zmod n) (zc.mono fun _ h => ⟨h.1, trivial⟩)
  rw [PoitouTate₃.limitLocalInvariant_res (K := ⊤) le_top (.zmod _) zc, hc, hf, pr_flip m tame_mem,
    localPairing_congr (unr_ext hφ m hx (fun j h => h1 j h trivial) ux e), localPairing_smul_left hx tame_mem, hχ] at this
  linear_combination -this

theorem localPairing_tame_eq_neg (hw : w ∉ pPlaces p) (hu : w.I ≤ F.G) {φ : F.G} (hφ : w.IsFrob F.G φ) (hx : x ∈ Z1 (tr F N) w.D) (ux : Unr x w) :
    pr w x (fun g => rd N (w.tame g)) = -x φ := by
  obtain ⟨n, rfl⟩ := hN.out
  have f0 : (w.resDeg F.G : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (w.resDeg_pos F.K).ne'
  obtain ⟨k, hk⟩ : ∃ k, (w.resDeg F.G : ℤ_[p]) ∣ (p : ℤ_[p]) ^ k :=
    ⟨_, (dvd_of_eq (PadicInt.unitCoeff_spec f0)).trans (Units.mul_left_dvd.2 dvd_rfl)⟩
  obtain ⟨u, u1, u2, u3⟩ := exists_unr (p ^ (k + n)) hφ
  have f : ZMod (p ^ (k + n)) →+* ZMod (p ^ n) := ZMod.castHom (pow_dvd_pow p (Nat.le_add_left n k)) _
  have key (c : ZMod (p ^ (k + n))) (e : w.resDeg F.G * c = 0) : f c = 0 := by
    obtain ⟨c, rfl⟩ := ZMod.ringHom_surjective (rd (p ^ (k + n))) c
    rw [← map_natCast (rd (p ^ (k + n))), ← map_mul, rd_eq_zero_iff_dvd, Nat.cast_pow, pow_add] at e
    rw [map_padicReduction, rd_eq_zero_iff_dvd, ← mul_dvd_mul_iff_left f0, Nat.cast_pow]
    exact (mul_dvd_mul_right hk _).trans e
  have := key _ (resDeg_mul_localPairing_tame_add_one hw hu hφ u1 u2 u3)
  have e : pr w (fun g => f (u g)) (fun g => rd (p ^ n) (w.tame g)) = f _ :=
    localPairing_map u1 (tame_mem (w := w)) f.toAddMonoidHom _ _ fun a b _ _ => by simp [map_padicReduction]
  rw [localPairing_congr (unr_ext hφ hx (cast_mem_tr f u1) ux (fun g hg => by simp [u2 g hg]) (by simp [u3])),
    localPairing_smul_left (cast_mem_tr f u1) tame_mem, e]
  rw [map_add, map_one] at this
  linear_combination x φ * this

theorem dε_eq_zero {g : F.G} : F.dε g = 0 ↔ eps p g = 1 := by
  change _ ↔ F.ε g = 1
  rw [← Units.val_eq_one, F.ε_eq, add_eq_left, mul_eq_zero, or_iff_right F.cast_q_ne_zero]

theorem dε_mem : (fun g => rd N (F.dε g)) ∈ Z1 (mu F N) H :=
  mem_Z1_of_continuous_of_cocycle (continuous_padicReduction.comp (F.continuous_dε.comp (by fun_prop))) fun a b _ _ => by simp [F.dε_mul]

theorem isDeep_iff_dε : w.IsDeep F.G ↔ ∀ g : F.G, ↑g ∈ w.D → F.dε g = 0 := by
  simp only [dε_eq_zero]
  refine ⟨fun d g hg => d.2 ⟨hg, g.2⟩, fun e => ?_⟩
  obtain ⟨φ, hφ⟩ := w.exists_isFrob F.K
  refine (hφ.isDeep_iff fun hw => ?_).2 (e ⟨φ, hφ.mem⟩ hφ.mem_D)
  have u : IsUnit ((p + 1 : ℕ) : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (by simp))
  obtain ⟨g, hg, a⟩ := exists_mem_I_eps_eq hw u.unit
  obtain ⟨n, n0, -, hn⟩ := F.G.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero g
  have := congrArg Units.val (e ⟨_, hn⟩ (pow_mem (w.I_le_D hg) n))
  rw [map_pow, a, Units.val_pow_eq_pow_val, u.unit_spec, Units.val_one, ← Nat.cast_pow, Nat.cast_eq_one] at this
  simp [n0.ne', hp.out.ne_zero] at this

end ArtinAllFields.BaseChange₃.UnitsAndCharacters
